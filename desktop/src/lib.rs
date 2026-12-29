//! What the window shows: the embedded pages, and the recurrence engine at /api.
//! The integral engine is WebAssembly inside the pages, as on the web site.
pub mod recurrence;

use std::io::Read;

mod embedded {
    include!(concat!(env!("OUT_DIR"), "/files.rs"));
}

pub struct Response {
    pub status: u16,
    pub mime: &'static str,
    pub body: Vec<u8>,
}

/// The pages may load nothing from outside the app.
pub const CSP: &str = "default-src 'self'; script-src 'self' 'unsafe-inline' 'wasm-unsafe-eval' blob:; \
    style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; font-src 'self' data:; \
    worker-src 'self' blob:; connect-src 'self' data: blob:; object-src 'none'; base-uri 'none'";

fn mime(name: &str) -> &'static str {
    match name.rsplit('.').next().unwrap_or("") {
        "html" => "text/html; charset=utf-8",
        "js" | "mjs" => "text/javascript; charset=utf-8",
        "css" => "text/css; charset=utf-8",
        "json" => "application/json",
        "wasm" => "application/wasm",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "woff" => "font/woff",
        "woff2" => "font/woff2",
        "txt" => "text/plain; charset=utf-8",
        _ => "application/octet-stream",
    }
}

/// `path` is the path of the URL, without its query.
pub fn respond(path: &str, body: &[u8]) -> Response {
    if path == "/api/recurrence" {
        let (status, value) = match recurrence::call(body) {
            Ok(value) => (200, value),
            Err(error) => (400, serde_json::json!({ "error": error })),
        };
        return Response { status, mime: "application/json", body: value.to_string().into_bytes() };
    }
    let mut name = path.trim_start_matches('/').to_string();
    if name.is_empty() || name.ends_with('/') {
        name.push_str("index.html");
    }
    match embedded::FILES.binary_search_by(|(n, _)| (*n).cmp(&name)) {
        Ok(i) => {
            let mut body = vec![];
            flate2::read::DeflateDecoder::new(embedded::FILES[i].1).read_to_end(&mut body).expect("embedded file");
            Response { status: 200, mime: mime(&name), body }
        }
        Err(_) => Response { status: 404, mime: "text/plain; charset=utf-8", body: b"not found".to_vec() },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pages_are_embedded_and_nothing_else_is_served() {
        for page in ["/", "/recurrence/", "/integral/", "/equashare/", "/recurrence/data/ids.json"] {
            assert_eq!(respond(page, b"").status, 200, "{page}");
        }
        assert_eq!(respond("/integral/engine/integral_lab_bg.wasm", b"").mime, "application/wasm");
        for path in ["/missing", "/../Cargo.toml", "/recurrence/../../src/lib.rs"] {
            assert_eq!(respond(path, b"").status, 404, "{path}");
        }
    }
}
