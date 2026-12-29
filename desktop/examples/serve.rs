//! Serves the pages of the app on 127.0.0.1 for the browser tests.
//! The app itself opens no port.
use math_practice_lab::{respond, CSP};
use std::{
    io::{BufRead, BufReader, Read, Write},
    net::{TcpListener, TcpStream},
};

fn handle(mut stream: TcpStream) -> std::io::Result<()> {
    let mut reader = BufReader::new(stream.try_clone()?);
    let (mut line, mut length) = (String::new(), 0);
    reader.read_line(&mut line)?;
    let path = line.split(' ').nth(1).unwrap_or("/").split('?').next().unwrap_or("/").to_string();
    loop {
        let mut header = String::new();
        if reader.read_line(&mut header)? <= 2 {
            break;
        }
        if let Some(value) = header.to_ascii_lowercase().strip_prefix("content-length:") {
            length = value.trim().parse().unwrap_or(0);
        }
    }
    let mut body = vec![0; length];
    reader.read_exact(&mut body)?;
    let r = respond(&path, &body);
    write!(stream, "HTTP/1.1 {} -\r\nContent-Type: {}\r\nContent-Security-Policy: {CSP}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", r.status, r.mime, r.body.len())?;
    stream.write_all(&r.body)
}

fn main() {
    let port = std::env::args().nth(1).unwrap_or("8790".into());
    let listener = TcpListener::bind(format!("127.0.0.1:{port}")).expect("port");
    for stream in listener.incoming().flatten() {
        std::thread::spawn(move || handle(stream));
    }
}
