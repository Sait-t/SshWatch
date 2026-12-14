fn main() {
    let mut res = winres::WindowsResource::new();
    res.set_icon("app.ico");
    if res.compile().is_err() {
        // Non-Windows hosts or missing tools: don't fail the build
    }
}