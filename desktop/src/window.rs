//! The window: WebView2 showing the embedded pages, without any network port.
use math_practice_lab::{respond, CSP};
use std::{borrow::Cow, collections::HashMap, path::PathBuf};
use tao::{
    dpi::{LogicalPosition, LogicalSize},
    event::{Event, WindowEvent},
    event_loop::{ControlFlow, EventLoopBuilder, EventLoopProxy, EventLoopWindowTarget},
    platform::windows::{IconExtWindows, WindowBuilderExtWindows},
    window::{Icon, Window, WindowBuilder, WindowId},
};
use windows_sys::Win32::UI::{
    Shell::ShellExecuteW,
    WindowsAndMessaging::{MessageBoxW, MB_ICONERROR, SW_SHOWNORMAL},
};
use wry::{http, NewWindowResponse, WebContext, WebView, WebViewBuilder, WebViewBuilderExtWindows};

const TITLE: &str = "数学演習ラボ";
/// How WebView2 shows the custom protocol app://localhost.
const ORIGIN: &str = "http://app.localhost/";

enum Request {
    Open(String),
}

fn wide(text: &str) -> Vec<u16> {
    text.encode_utf16().chain([0]).collect()
}

/// Web pages outside the app open in the usual browser.
fn open_in_browser(url: &str) {
    if url.starts_with("https://") {
        let (verb, url) = (wide("open"), wide(url));
        unsafe { ShellExecuteW(std::ptr::null_mut(), verb.as_ptr(), url.as_ptr(), std::ptr::null(), std::ptr::null(), SW_SHOWNORMAL) };
    }
}

fn fail(message: &str) -> ! {
    let (text, title) = (wide(message), wide(TITLE));
    unsafe { MessageBoxW(std::ptr::null_mut(), text.as_ptr(), title.as_ptr(), MB_ICONERROR) };
    std::process::exit(1);
}

/// 1200×820, or less on a small screen, in the middle of it.
fn placement(target: &EventLoopWindowTarget<Request>) -> (LogicalSize<f64>, Option<LogicalPosition<f64>>) {
    let wanted = LogicalSize::new(1200.0, 820.0);
    let Some(monitor) = target.primary_monitor() else { return (wanted, None) };
    let (screen, origin) = (monitor.size().to_logical::<f64>(monitor.scale_factor()), monitor.position().to_logical::<f64>(monitor.scale_factor()));
    // room for the title bar and the taskbar
    let size = LogicalSize::new(wanted.width.min(screen.width - 40.0), wanted.height.min(screen.height - 110.0));
    let position = LogicalPosition::new(origin.x + (screen.width - size.width) / 2.0, origin.y + (screen.height - 80.0 - size.height).max(0.0) / 2.0);
    (size, Some(position))
}

/// The arguments wry gives by default; the test in .github/workflows/desktop.yml adds a port.
fn browser_arguments() -> String {
    let mut arguments = String::from("--disable-features=msWebOOUI,msPdfOOUI,msSmartScreenProtection");
    if let Some(port) = std::env::var("MATH_PRACTICE_LAB_TEST_PORT").ok().and_then(|p| p.parse::<u16>().ok()) {
        arguments.push_str(&format!(" --remote-debugging-port={port}"));
    }
    arguments
}

fn open(url: &str, target: &EventLoopWindowTarget<Request>, proxy: &EventLoopProxy<Request>, context: &mut WebContext) -> (Window, WebView) {
    let icon = Icon::from_resource(1, None).ok();
    let (size, position) = placement(target);
    let mut builder = WindowBuilder::new()
        .with_title(if url.contains("/equashare/") { "Equashare" } else { TITLE })
        .with_inner_size(size)
        .with_min_inner_size(LogicalSize::new(360.0, 480.0))
        .with_window_icon(icon.clone())
        .with_taskbar_icon(icon);
    if let Some(position) = position {
        builder = builder.with_position(position);
    }
    let window = builder
        .build(target)
        .unwrap_or_else(|e| fail(&format!("ウィンドウを作れませんでした。\n{e}")));
    let proxy = proxy.clone();
    let view = WebViewBuilder::new_with_web_context(context)
        .with_custom_protocol("app".into(), |_, request| {
            let r = respond(request.uri().path(), request.body());
            http::Response::builder()
                .status(r.status)
                .header("Content-Type", r.mime)
                .header("Content-Security-Policy", CSP)
                .header("Cache-Control", "no-store")
                .body(Cow::Owned(r.body))
                .unwrap()
        })
        .with_navigation_handler(|url| {
            let inside = url.starts_with(ORIGIN) || url.starts_with("app://localhost/") || url.starts_with("blob:") || url.starts_with("about:");
            if !inside {
                open_in_browser(&url);
            }
            inside
        })
        .with_new_window_req_handler(move |url, _| {
            if url.starts_with(ORIGIN) {
                let _ = proxy.send_event(Request::Open(url));
            } else {
                open_in_browser(&url);
            }
            NewWindowResponse::Deny
        })
        .with_clipboard(true)
        .with_additional_browser_args(browser_arguments())
        .with_url(url)
        .build(&window)
        .unwrap_or_else(|e| {
            fail(&format!("画面を表示できませんでした。Microsoft Edge WebView2 ランタイムが入っているか確かめてください。\nhttps://developer.microsoft.com/microsoft-edge/webview2/\n\n{e}"))
        });
    (window, view)
}

pub fn run() {
    let event_loop = EventLoopBuilder::<Request>::with_user_event().build();
    let proxy = event_loop.create_proxy();
    // The theme and the record of past problems are kept here.
    let data = std::env::var_os("LOCALAPPDATA").map(|dir| PathBuf::from(dir).join("MathPracticeLab"));
    let mut context = WebContext::new(data);
    let mut windows: HashMap<WindowId, (Window, WebView)> = HashMap::new();
    let (window, view) = open("app://localhost/recurrence/", &event_loop, &proxy, &mut context);
    windows.insert(window.id(), (window, view));
    event_loop.run(move |event, target, flow| {
        *flow = ControlFlow::Wait;
        match event {
            Event::UserEvent(Request::Open(url)) => {
                let (window, view) = open(&url, target, &proxy, &mut context);
                windows.insert(window.id(), (window, view));
            }
            Event::WindowEvent { window_id, event: WindowEvent::CloseRequested, .. } => {
                windows.remove(&window_id);
                if windows.is_empty() {
                    *flow = ControlFlow::Exit;
                }
            }
            _ => {}
        }
    });
}
