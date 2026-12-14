// sshwatch - tray app that watches for SSH (sshd) connections on this PC.
// Right-click the tray icon to exit. Logs to sshwatch.log next to the exe.

#![windows_subsystem = "windows"]

use std::collections::HashMap;
use std::ffi::OsStr;
use std::fs::OpenOptions;
use std::io::Write;
use std::mem;
use std::os::windows::ffi::OsStrExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicIsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use winapi::ctypes::c_void;
use winapi::shared::minwindef::{UINT, WPARAM, LPARAM};
use winapi::shared::windef::{HWND, HMENU, POINT};
use winapi::um::libloaderapi::GetModuleHandleW;
use winapi::um::shellapi::{
    NIM_ADD, NIM_DELETE, NIF_ICON, NIF_MESSAGE, NIF_TIP, NOTIFYICONDATAW, Shell_NotifyIconW,
};
use winapi::um::winuser::*;

fn wide(s: &str) -> Vec<u16> {
    OsStr::new(s).encode_wide().chain(std::iter::once(0)).collect()
}

const WM_TRAYICON: u32 = WM_APP + 1;
const ID_EXIT: usize = 1001;
const ID_VOLMENU: usize = 1002;   // tray menu item: open volume dialog
const ID_VOL_DLG_TEST: usize = 201; // "Test sound" button in volume dialog
const ID_VOL_DLG_DONE: usize = 202; // "Done" button in volume dialog
const ID_VOL_DLG_LABEL: usize = 203; // "% currently set" label
static CURRENT_VOL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(50);
static VOL_DLG_HWND: AtomicIsize = AtomicIsize::new(0);
static VOL_TRK_HWND: AtomicIsize = AtomicIsize::new(0);
static VOL_LBL_HWND: AtomicIsize = AtomicIsize::new(0);
const CLASS_NAME: &str = "SshWatchTrayWindow";
const ICON_ID: u32 = 1; // resource id from app.ico via build.rs (winres)

// --- volume-adjustable audio via winmm waveOut ---

#[repr(C)]
struct WaveFormatEx {
    w_format_tag: u16,
    n_channels: u16,
    n_samples_per_sec: u32,
    n_avg_bytes_per_sec: u32,
    n_block_align: u16,
    n_bits_per_sample: u16,
    cb_size: u16,
}

#[repr(C)]
struct WaveHdr {
    lp_data: *mut c_void,
    dw_buffer_length: u32,
    dw_bytes_recorded: u32,
    dw_user: usize,
    dw_flags: u32,
    dw_loops: u32,
    lp_next: *mut WaveHdr,
    reserved: usize,
}

#[link(name = "winmm")]
extern "system" {
    fn waveOutOpen(lphwo: *mut isize, u_device_id: u32, pwfx: *const WaveFormatEx, callback: isize, instance: isize, flags: u32) -> u32;
    fn waveOutClose(hwo: isize) -> u32;
    fn waveOutPrepareHeader(hwo: isize, pwh: *mut WaveHdr, cbwh: u32) -> u32;
    fn waveOutUnprepareHeader(hwo: isize, pwh: *mut WaveHdr, cbwh: u32) -> u32;
    fn waveOutWrite(hwo: isize, pwh: *mut WaveHdr, cbwh: u32) -> u32;
}

// -2 = not initialized, -1 = open failed (fall back to Beep), >= 0 = device handle
static WAVE_OUT: AtomicIsize = AtomicIsize::new(-2);

fn cfg_path() -> Option<PathBuf> {
    std::env::current_exe().ok()
        .and_then(|p| p.parent().map(|x| x.join("volume.cfg")))
}

fn load_volume_percent() -> usize {
    cfg_path().and_then(|p| std::fs::read_to_string(p).ok())
        .and_then(|s| s.trim().parse::<usize>().ok())
        .map(|v| v.clamp(1, 100))
        .unwrap_or(50)
}

fn save_volume_percent(v: usize) {
    if let Some(p) = cfg_path() {
        let _ = std::fs::write(p, v.to_string());
    }
}

const POLL_SECONDS: u64 = 5;
const TCP_STATE_ESTABLISHED: u32 = 5;
const AF_INET: u32 = 2;
const AF_INET6: u32 = 23;
const TCP_TABLE_OWNER_PID_ALL: i32 = 5; // MIB_TCPROW_OWNER_PID / MIB_TCP6ROW_OWNER_PID

#[repr(C)]
struct SystemTime32 {
    year: u16, month: u16, day_of_week: u16, day: u16,
    hour: u16, minute: u16, second: u16, milliseconds: u16,
}

#[link(name = "kernel32")]
extern "system" {
    fn Beep(dw_freq: u32, dw_duration: u32) -> i32;
    fn GetStdHandle(n_console_handle: i32) -> isize;
    fn GetConsoleMode(console_handle: isize, mode: *mut u32) -> i32;
    fn SetConsoleMode(console_handle: isize, mode: u32) -> i32;
    fn GetLocalTime(lpsystemtime: *mut SystemTime32);
    fn OpenProcess(dw_desired_access: u32, b_inherit_handle: i32, dw_process_id: u32) -> isize;
    fn QueryFullProcessImageNameW(h_process: isize, dw_flags: u32, lp_exe_name: *mut u16, lpdw_size: *mut u32) -> i32;
    fn CloseHandle(h: isize) -> i32;
}

#[link(name = "psapi")]
extern "system" {
    fn EnumProcesses(lpid_process_array: *mut u32, cb: u32, lpcb_returned: *mut u32) -> i32;
}

#[link(name = "iphlpapi")]
extern "system" {
    fn GetExtendedTcpTable(
        p_tcp_table: *mut u8,
        pdw_size: *mut u32,
        b_order: i32,
        ul_af: u32,
        table_class: i32,
        reserved: u32,
    ) -> i32;
}

#[derive(Clone)]
struct Conn {
    key: String,
    remote: String,
    // Peer endpoint (host:port) seen from this machine's side, port-agnostic:
    // lets a raw socket and its loopback relay resolve to the same endpoint.
    endpoint: String,
    proc_name: String,
    pid: u32,
}

// --- volume dialog: slider, live label, test-sound button ---
// Trackbar common messages (not all exported by winapi)
const TBM_RANGE: u32 = 1028; // WM_USER + 4
const TBM_SETPOS: u32 = 1029; // WM_USER + 5
const TBM_GETPOS: u32 = 1032; // WM_USER + 8

fn makelparam(lo: i32, hi: i32) -> isize {
    (lo as u32 as isize) | ((hi as u32 as isize) << 16)
}

fn vol_label_text(v: usize) -> Vec<u16> {
    wide(&format!("Notification volume: {}%", v))
}

fn update_vol_label() {
    let lbl = VOL_LBL_HWND.load(Ordering::Relaxed) as HWND;
    if lbl != std::ptr::null_mut() {
        let v = CURRENT_VOL.load(Ordering::Relaxed);
        let t = vol_label_text(v);
        unsafe { SetWindowTextW(lbl, t.as_ptr()); }
    }
}

unsafe extern "system" fn vol_dlg_proc(hwnd: HWND, msg: u32, wp: WPARAM, lp: LPARAM) -> isize {
    match msg {
        WM_HSCROLL => {
            let trk = VOL_TRK_HWND.load(Ordering::Relaxed) as HWND;
            let pos = SendMessageW(trk, TBM_GETPOS, 0, 0) as usize;
            CURRENT_VOL.store(pos, Ordering::Relaxed);
            update_vol_label();
            if wp as u32 == 6 { // SB_ENDSCROLL
                save_volume_percent(pos);
            }
        }
        WM_COMMAND => {
            match wp as usize {
                ID_VOL_DLG_TEST => play_connected(),
                ID_VOL_DLG_DONE => { DestroyWindow(hwnd); return 0; }
                _ => {}
            }
        }
        WM_CLOSE => {
            save_volume_percent(CURRENT_VOL.load(Ordering::Relaxed));
            VOL_DLG_HWND.store(0, Ordering::Relaxed);
            DestroyWindow(hwnd);
            return 0;
        }
        WM_DESTROY => {
            VOL_DLG_HWND.store(0, Ordering::Relaxed);
            VOL_TRK_HWND.store(0, Ordering::Relaxed);
            VOL_LBL_HWND.store(0, Ordering::Relaxed);
            return DefWindowProcW(hwnd, msg, wp, lp);
        }
        _ => return DefWindowProcW(hwnd, msg, wp, lp),
    }
    0
}

fn open_volume_dialog(_main_hwnd: HWND) {
    // Already open? Just focus it.
    let existing = VOL_DLG_HWND.load(Ordering::Relaxed) as HWND;
    if existing != std::ptr::null_mut() {
        unsafe {
            ShowWindow(existing, SW_RESTORE);
            SetForegroundWindow(existing);
        }
        return;
    }
    unsafe {
        let class_name = wide("SshWatchVolumeDlg");
        let mut wc: WNDCLASSW = mem::zeroed();
        wc.lpfnWndProc = Some(vol_dlg_proc);
        wc.hInstance = GetModuleHandleW(std::ptr::null());
        wc.hbrBackground = 16 as _; // (COLOR_BTNFACE + 1) as HBRUSH
        wc.lpszClassName = class_name.as_ptr();
        RegisterClassW(&wc);

        let title = wide("SshWatch - Volume");
        let hinst = GetModuleHandleW(std::ptr::null());
        let hwnd = CreateWindowExW(
            0, class_name.as_ptr(), title.as_ptr(),
            WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU,
            CW_USEDEFAULT, CW_USEDEFAULT, 340, 180,
            std::ptr::null_mut(), std::ptr::null_mut(), hinst, std::ptr::null_mut(),
        );
        if hwnd == std::ptr::null_mut() { return; }
        VOL_DLG_HWND.store(hwnd as isize, Ordering::Relaxed);

        let v = CURRENT_VOL.load(Ordering::Relaxed);
        let lbl_text = vol_label_text(v);
        let label = CreateWindowExW(0, wide("STATIC").as_ptr(), lbl_text.as_ptr(),
            WS_CHILD | WS_VISIBLE, 15, 15, 300, 22,
            hwnd, (ID_VOL_DLG_LABEL as HMENU), hinst, std::ptr::null_mut());
        VOL_LBL_HWND.store(label as isize, Ordering::Relaxed);

        let trk = CreateWindowExW(0, wide("msctls_trackbar32").as_ptr(), std::ptr::null(),
            WS_CHILD | WS_VISIBLE | 0x1 /*TBS_AUTOTICKS*/, 15, 45, 300, 40,
            hwnd, (2 as HMENU), hinst, std::ptr::null_mut());
        VOL_TRK_HWND.store(trk as isize, Ordering::Relaxed);
        SendMessageW(trk, TBM_RANGE, 0, makelparam(5, 100));
        SendMessageW(trk, TBM_SETPOS, 1, v as isize);

        let test_w = wide("Test sound");
        CreateWindowExW(0, wide("BUTTON").as_ptr(), test_w.as_ptr(),
            WS_CHILD | WS_VISIBLE | 0x0 /*BS_PUSHBUTTON*/, 15, 95, 145, 30,
            hwnd, (ID_VOL_DLG_TEST as HMENU), hinst, std::ptr::null_mut());
        let done_w = wide("Done");
        CreateWindowExW(0, wide("BUTTON").as_ptr(), done_w.as_ptr(),
            WS_CHILD | WS_VISIBLE | 0x0, 170, 95, 145, 30,
            hwnd, (ID_VOL_DLG_DONE as HMENU), hinst, std::ptr::null_mut());

        ShowWindow(hwnd, SW_SHOW);
        SetForegroundWindow(hwnd);
    }
}

unsafe extern "system" fn wnd_proc(hwnd: HWND, msg: u32, wp: usize, lp: isize) -> isize {
    match msg {
        WM_TRAYICON => match lp as u32 {
            WM_LBUTTONDBLCLK => PostQuitMessage(0),
            WM_RBUTTONUP => {
                let menu = CreatePopupMenu();
                let vol_text = wide("Volume...");
                AppendMenuW(menu, MF_STRING, ID_VOLMENU, vol_text.as_ptr());
                AppendMenuW(menu, 0x00000800 /*MF_SEPARATOR*/, 0, std::ptr::null());
                let text = wide("Exit SshWatch");
                AppendMenuW(menu, MF_STRING, ID_EXIT, text.as_ptr());
                let mut pt: POINT = mem::zeroed();
                GetCursorPos(&mut pt);
                SetForegroundWindow(hwnd);
                TrackPopupMenu(menu, TPM_RIGHTBUTTON, pt.x, pt.y, 0, hwnd, std::ptr::null());
                PostMessageW(hwnd, WM_NULL, 0, 0);
                DestroyMenu(menu);
            }
            _ => {}
        },
        WM_COMMAND => {
            if wp == ID_EXIT {
                PostQuitMessage(0);
            } else if wp == ID_VOLMENU {
                open_volume_dialog(hwnd);
            }
        }
        WM_DESTROY => PostQuitMessage(0),
        _ => return DefWindowProcW(hwnd, msg, wp, lp),
    }
    0
}

fn timestamp() -> String {
    unsafe {
        let mut st: SystemTime32 = mem::zeroed();
        GetLocalTime(&mut st);
        format!(
            "{:04}-{:02}-{:02} {:02}:{:02}:{:02}",
            st.year, st.month, st.day, st.hour, st.minute, st.second
        )
    }
}

fn write_log(log_path: &std::path::Path, message: &str) {
    if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(log_path) {
        let _ = writeln!(f, "{}  {}", timestamp(), message);
    }
}

fn process_map() -> HashMap<u32, String> {
    let mut map = HashMap::new();
    unsafe {
        const MAX_PROCS: usize = 8192;
        let mut pids = [0u32; MAX_PROCS];
        let mut ret = 0u32;
        if EnumProcesses(pids.as_mut_ptr(), (MAX_PROCS * 4) as u32, &mut ret) == 0 {
            return map;
        }
        let count = (ret / 4).min(MAX_PROCS as u32) as usize;
        let mut buf = [0u16; 1024];
        for i in 0..count {
            // PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
            let h = OpenProcess(0x1000, 0, pids[i]);
            if h == 0 || h == -1 { continue; }
            let mut len = buf.len() as u32;
            if QueryFullProcessImageNameW(h, 0, buf.as_mut_ptr(), &mut len) != 0 {
                let full = String::from_utf16_lossy(&buf[..len as usize]);
                let name = full.rsplit(['\\', '/']).next().unwrap_or(&full).to_lowercase();
                map.insert(pids[i], name);
            }
            CloseHandle(h);
        }
    }
    map
}

fn tcp_table(af: u32) -> Vec<u8> {
    // Returns raw bytes: [u32 count][rows...]
    unsafe {
        let mut size: u32 = 0;
        let r = GetExtendedTcpTable(std::ptr::null_mut(), &mut size, 0, af, TCP_TABLE_OWNER_PID_ALL, 0);
        if r != 122 || size == 0 { return vec![]; } // 122 = ERROR_INSUFFICIENT_BUFFER
        let mut buf = vec![0u8; size as usize];
        let r = GetExtendedTcpTable(buf.as_mut_ptr(), &mut size, 0, af, TCP_TABLE_OWNER_PID_ALL, 0);
        if r != 0 { return vec![]; }
        buf
    }
}

fn ssh_connections() -> Vec<Conn> {
    let procs = process_map();
    let mut out = Vec::new();

    // IPv4: MIB_TCPROW_OWNER_PID (stride 24): state@0 (LE u32), localaddr@4,
    // localport@8 (BE u16), remoteaddr@12, remoteport@16 (BE u16), pid@20 (LE u32)
    let buf = tcp_table(AF_INET);
    if buf.len() >= 4 {
        let count = u32::from_ne_bytes(buf[0..4].try_into().unwrap()) as usize;
        for i in 0..count {
            let off = 4 + i * 24;
            if off + 24 > buf.len() { break; }
            let state = u32::from_ne_bytes(buf[off..off + 4].try_into().unwrap());
            if state != TCP_STATE_ESTABLISHED { continue; }
            let laddr = &buf[off + 4..off + 8];
            let lport = u16::from_be_bytes(buf[off + 8..off + 10].try_into().unwrap());
            let raddr = &buf[off + 12..off + 16];
            let rport = u16::from_be_bytes(buf[off + 16..off + 18].try_into().unwrap());
            let pid = u32::from_ne_bytes(buf[off + 20..off + 24].try_into().unwrap());
            let name = procs.get(&pid).cloned().unwrap_or_default();
            let fmt_ip = |a: &[u8]| format!("{}.{}.{}.{}", a[0], a[1], a[2], a[3]);
            let remote = fmt_ip(raddr);
            let local = fmt_ip(laddr);
            // Peer = whichever side is NOT the local sshd port; port-agnostic so
            // the raw socket and its loopback relay share one endpoint key.
            // If neither side is port 22, skip (otherwise any unrelated busy
            // session on a machine running sshd would be reported).
            if lport != 22 && rport != 22 { continue; }
            let endpoint = if lport == 22 { format!("{}:{}", remote, rport) } else { format!("{}:{}", local, lport) };
            let name = if name.is_empty() { if lport == 22 { "sshd".to_string() } else { "unknown (protected)".to_string() } } else { name };
            out.push(Conn {
                key: format!("{} pid={}", endpoint, pid),
                remote, proc_name: name, pid, endpoint,
            });
        }
    }

    // IPv6: MIB_TCP6ROW_OWNER_PID = local[16] scope(4) lport(4) remote[16] scope(4) rport(4) state(4) pid(4), stride 56
    let buf = tcp_table(AF_INET6);
    if buf.len() >= 4 {
        let count = u32::from_ne_bytes(buf[0..4].try_into().unwrap()) as usize;
        for i in 0..count {
            let off = 4 + i * 56;
            if off + 56 > buf.len() { break; }
            let state = u32::from_ne_bytes(buf[off + 48..off + 52].try_into().unwrap());
            if state != TCP_STATE_ESTABLISHED { continue; }
            let la = &buf[off..off + 16];
            let lport = u16::from_be_bytes(buf[off + 20..off + 22].try_into().unwrap());
            let ra = &buf[off + 24..off + 40];
            let rport = u16::from_be_bytes(buf[off + 44..off + 46].try_into().unwrap());
            let pid = u32::from_ne_bytes(buf[off + 52..off + 56].try_into().unwrap());
            let name = procs.get(&pid).cloned().unwrap_or_default();
            let fmt_ip = |a: &[u8]| format!("{:02x}{:02x}{:02x}{:02x}..{:02x}{:02x}{:02x}{:02x}", a[0], a[1], a[2], a[3], a[12], a[13], a[14], a[15]);
            let remote = fmt_ip(ra);
            let local = fmt_ip(la);
            if lport != 22 && rport != 22 { continue; }
            let endpoint = if lport == 22 { format!("{}:{}", remote, rport) } else { format!("{}:{}", local, lport) };
            let name = if name.is_empty() { if lport == 22 { "sshd".to_string() } else { "unknown (protected)".to_string() } } else { name };
            out.push(Conn {
                key: format!("{} pid={}", endpoint, pid),
                remote: remote.clone(), proc_name: name, pid, endpoint,
            });
        }
    }

    // One entry per peer endpoint, so a single alarm fires per session.
    out.sort_by(|a, b| a.endpoint.cmp(&b.endpoint));
    out.dedup_by(|a, b| a.endpoint == b.endpoint);
    out.sort_by(|a, b| a.key.cmp(&b.key));
    out
}

/// Soft multi-note chime: one continuous buffer, gentle fades, warm tone
/// (fundamental plus a quiet octave). Notes are (frequency_hz, seconds).
fn play_chime(notes: &[(u32, f64)], amp: f64) {
    let vol = CURRENT_VOL.load(Ordering::Relaxed) as f64 / 100.0 * amp;
    const SR: f64 = 44100.0;
    let fade = (SR * 0.025) as usize; // 25 ms ramps - no clicks
    let total: usize = notes.iter().map(|n| (SR * n.1) as usize).sum();
    if total == 0 { return; }
    let mut buf: Vec<i16> = vec![0; total];
    let mut off = 0usize;
    for &(freq, secs) in notes {
        let n = (SR * secs) as usize;
        let atk = fade.min(n / 4);
        let rel = fade.min(n / 4);
        for j in 0..n {
            if off + j >= buf.len() { break; }
            let env = if j < atk { j as f64 / atk as f64 }
                      else if j > n - rel { (n - j) as f64 / rel as f64 }
                      else { 1.0 };
            let t = j as f64 / SR;
            let s = ((2.0 * std::f64::consts::PI * freq as f64 * t).sin()
                   + 0.25 * (4.0 * std::f64::consts::PI * freq as f64 * t).sin()) / 1.25;
            buf[off + j] = (s * env * vol * i16::MAX as f64) as i16;
        }
        off += n;
    }
    let h = WAVE_OUT.load(Ordering::Relaxed);
    if h < 0 {
        // Fallback: short beep at the first note's frequency
        if let Some(&(f, _)) = notes.first() {
            let _ = unsafe { Beep(f, 200) };
        }
        return;
    }
    unsafe {
        let mut hdr: WaveHdr = mem::zeroed();
        hdr.lp_data = buf.as_mut_ptr() as *mut c_void;
        hdr.dw_buffer_length = (buf.len() * 2) as u32;
        if waveOutPrepareHeader(h, &mut hdr, mem::size_of::<WaveHdr>() as u32) != 0 { return; }
        waveOutWrite(h, &mut hdr, mem::size_of::<WaveHdr>() as u32);
        while hdr.dw_flags & 0x1 == 0 { thread::sleep(Duration::from_millis(10)); }
        waveOutUnprepareHeader(h, &mut hdr, mem::size_of::<WaveHdr>() as u32);
    }
}

fn play_connected() {
    // gentle rising two-note chime (E5 -> A5)
    play_chime(&[(659, 0.14), (880, 0.28)], 0.4);
}

fn play_disconnected() {
    // gentle falling two-note chime (D5 -> G4)
    play_chime(&[(587, 0.14), (392, 0.28)], 0.4);
}

fn show_toast(title: &str, body: &str) {
    let _ = notify_rust::Notification::new()
        .summary(title)
        .body(body)
        .show();
}

/// Track SSH peers by remote IP: one alert per IP appearing/disappearing,
/// no matter how many sockets/ports that IP has open.
fn check_connections(known: &mut std::collections::HashSet<String>, log_path: &std::path::Path) {
    let mut current: Vec<String> = ssh_connections().into_iter().map(|c| c.remote).collect();
    current.sort();
    current.dedup();

    for ip in &current {
        if !known.contains(ip) {
            known.insert(ip.clone());
            write_log(log_path, &format!("CONNECTED: {}", ip));
            show_toast("SSH: someone connected", &format!("Incoming SSH session from {}", ip));
            play_connected();
        }
    }

    let gone: Vec<String> = known.iter().filter(|ip| !current.contains(ip)).cloned().collect();
    for ip in gone {
        known.remove(&ip);
        write_log(log_path, &format!("DISCONNECTED: {}", ip));
        show_toast("SSH: session ended", &format!("Connection with {} closed", ip));
        play_disconnected();
    }
}

fn main() {
    if std::env::args().any(|a| a == "--dump-procs") {
        for (pid, name) in process_map() {
            println!("{:>7}  {:?}", pid, name);
        }
        return;
    }

    let log_path = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(|x| x.join("sshwatch.log")))
        .unwrap_or_else(|| PathBuf::from("sshwatch.log"));

    // Single instance: named mutex
    unsafe {
        let mutex_name = wide("Local\\SshWatch_SingleInstance");
        let _mutex = winapi::um::synchapi::CreateMutexW(std::ptr::null_mut(), 1, mutex_name.as_ptr());
        if winapi::um::errhandlingapi::GetLastError() == 183 {
            // ERROR_ALREADY_EXISTS
            let title = wide("SshWatch");
            let text = wide("SshWatch is already running (check the tray).");
            MessageBoxW(std::ptr::null_mut(), text.as_ptr(), title.as_ptr(), 0x40);
            return;
        }
    }

    // Audio: load saved volume and open the waveform-output device.
    CURRENT_VOL.store(load_volume_percent(), Ordering::Relaxed);
    unsafe {
        let wfx = WaveFormatEx {
            w_format_tag: 1, // PCM
            n_channels: 1,
            n_samples_per_sec: 44100,
            n_avg_bytes_per_sec: 44100 * 2,
            n_block_align: 2,
            n_bits_per_sample: 16,
            cb_size: 0,
        };
        let mut hwo: isize = 0;
        // 0x00020000 = SND_ASYNC; 0xFFFFFFFF = WAVE_MAPPER
        let r = waveOutOpen(&mut hwo, 0xFFFFFFFF, &wfx, 0, 0, 0x00020000);
        WAVE_OUT.store(if r == 0 { hwo } else { -1 }, Ordering::Relaxed);
    }

    unsafe {
        let hinst = GetModuleHandleW(std::ptr::null());
        let class_name = wide(CLASS_NAME);
        let mut wc: WNDCLASSW = mem::zeroed();
        wc.lpfnWndProc = Some(wnd_proc);
        wc.hInstance = hinst;
        wc.lpszClassName = class_name.as_ptr();
        RegisterClassW(&wc);

        let title = wide("SshWatch");
        let hwnd = CreateWindowExW(0, class_name.as_ptr(), title.as_ptr(), WS_OVERLAPPED,
            0, 0, 0, 0, std::ptr::null_mut(), std::ptr::null_mut(), hinst, std::ptr::null_mut());

        // Tray icon
        let mut nid: NOTIFYICONDATAW = mem::zeroed();
        nid.cbSize = mem::size_of::<NOTIFYICONDATAW>() as UINT;
        nid.hWnd = hwnd;
        nid.uID = 1;
        nid.uFlags = NIF_MESSAGE | NIF_ICON | NIF_TIP;
        nid.uCallbackMessage = WM_TRAYICON;
        nid.hIcon = LoadIconW(hinst, std::ptr::null_mut()); // IDI_APPLICATION; replaced below if our icon loaded
        let custom_icon = LoadIconW(hinst, 1 as *const u16); // resource ID 1 from winres
        if !custom_icon.is_null() { nid.hIcon = custom_icon; }
        let tip = wide("SshWatch - watching SSH connections");
        for (i, &c) in tip.iter().enumerate().take(128) {
            nid.szTip[i] = c;
        }
        Shell_NotifyIconW(NIM_ADD, &mut nid);

        write_log(&log_path, "--- SshWatch starting (tray mode) ---");

        // Baseline existing connections without alerting
        let mut known: std::collections::HashSet<String> = std::collections::HashSet::new();
        for c in ssh_connections() {
            known.insert(c.remote.clone());
        }
        if !known.is_empty() {
            write_log(&log_path, &format!("Baseline: {} existing connection(s) tracked.", known.len()));
        }

        let mut last = Instant::now() - Duration::from_secs(POLL_SECONDS);
        let mut msg = mem::zeroed();
        'running: loop {
            while PeekMessageW(&mut msg, std::ptr::null_mut(), 0, 0, PM_REMOVE) != 0 {
                if msg.message == WM_QUIT { break 'running; }
                TranslateMessage(&mut msg);
                DispatchMessageW(&mut msg);
            }
            if last.elapsed() >= Duration::from_secs(POLL_SECONDS) {
                last = Instant::now();
                check_connections(&mut known, &log_path);
            }
            thread::sleep(Duration::from_millis(100));
        }

        Shell_NotifyIconW(NIM_DELETE, &mut nid);
        DestroyWindow(hwnd);
        let hwo = WAVE_OUT.load(Ordering::Relaxed);
        if hwo >= 0 {
            waveOutClose(hwo);
        }
        write_log(&log_path, "--- SshWatch stopped ---");
    }
}
