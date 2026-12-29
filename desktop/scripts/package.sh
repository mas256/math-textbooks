#!/usr/bin/env bash
# Builds the app and its installer on Linux: desktop/build/MathPracticeLab_<version>_x64-setup.exe
# Needs desktop/dist (scripts/assemble.py), gcc-mingw-w64-x86-64, nsis and the Rust target below.
set -euo pipefail
cd "$(dirname "$0")/.."
target=x86_64-pc-windows-gnu
version="$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml | head -1)"
revision="$(sed -n 's/.*rev = "\([0-9a-f]*\)".*/\1/p' Cargo.toml)"
if ! grep -q "\"$revision\"" ../recurrence/engine-lock.json; then
  echo "Cargo.toml and recurrence/engine-lock.json name different engines" >&2
  exit 1
fi
cargo build --release --locked --target "$target"
files=build/files
rm -rf build && mkdir -p "$files"
cp "target/$target/release/math-practice-lab.exe" "$files/MathPracticeLab.exe"
loader="$(cargo metadata --format-version 1 --locked --filter-platform "$target" \
  | jq -r '.packages[] | select(.name == "webview2-com-sys").manifest_path')"
cp "$(dirname "$loader")/x64/WebView2Loader.dll" "$files/WebView2Loader.dll"
out="MathPracticeLab_${version}_x64-setup.exe"
makensis -V2 -INPUTCHARSET UTF8 -DVERSION="$version" -DFILES="$files" -DOUT="build/$out" installer.nsi
sha256sum "build/$out" "$files"/*
