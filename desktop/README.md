# 数学演習ラボ（Windows アプリ）

漸化式と積分の問題を、インターネットなしで生成・出題する Windows 10・11（64ビット）用のアプリです。画面と操作は教科書サイトの[漸化式](../recurrence/README.md)・[積分](../integral/README.md)の問題生成と同じで、サイトのファイルから作ります。

| | 漸化式 | 積分 |
| --- | --- | --- |
| 出題 | Lv1〜5 は内蔵のエンジンが123種類の型からその場で生成。Lv6 は固定問題60問 | 内蔵のエンジンが299種類の型からその場で生成（2,586問） |
| 答えの検査 | 初期条件と漸化式を n=1〜20 で厳密計算 | 微分と数値積分 |
| Lean による証明 | 教科書サイトと同じ問題（番号の最後が3桁）だけ | 開発時に全問 |

## 使い方

1. `MathPracticeLab_<版>_x64-setup.exe` を実行します。管理者の権限は要りません。署名をしていないため「Windows によって PC が保護されました」と表示されることがあります。その場合は「詳細情報」→「実行」を選びます。
2. デスクトップかスタートメニューの「数学演習ラボ」から起動します。
3. 「番号」のボタンで、問題の番号（まとめて出題では14問の番号）をコピーできます。左の「番号から開く」に入れると、同じ問題を開きます。教科書サイトの共有リンクも入れられます。

出題の記録と表示の設定は `%LOCALAPPDATA%\MathPracticeLab` に置きます。削除は Windows の「インストールされているアプリ」から行い、このフォルダーも消えます。

## 漸化式の番号

番号は `09-02-48213` のように「系統-細分類-問題」です。系統と細分類の番号は [`recurrence/ids.json`](../recurrence/ids.json) にあり、サイトと共通です。

- 最後が3桁の番号は、サイトの問題バンクの問題です。
- 1000〜999999 は、エンジンが係数を選ぶときの種です。同じ版のエンジンなら、どのパソコンでも同じ問題になります。サイトでは開けません。エンジンの版が変わると、別の問題になることがあります。

## しくみ

- `src/lib.rs` が、埋め込んだ画面と漸化式エンジン（`src/recurrence.rs`）を返します。積分エンジンは、サイトと同じ WebAssembly です。
- `src/window.rs` が WebView2 の窓を作ります。通信用のポートは開きません。画面からの外部への読み込みは CSP で禁じています。外部のページへのリンクは、いつものブラウザーで開きます。
- `scripts/assemble.py` が、組み立てたサイトからアプリの画面（`dist/`）を作ります。教科書の一覧を外し、MathJax を同梱し、`web/` の部品を加えます。

## 作り方（Linux）

積分エンジンと Equashare を置いてから（`.github/actions/` の build-integral・build-equashare）、次を実行します。

```bash
rustup target add x86_64-pc-windows-gnu
sudo apt-get install gcc-mingw-w64-x86-64 nsis
desktop/scripts/get-mathjax.sh /tmp/mathjax
python3 recurrence/scripts/assemble-site.py
MATHJAX_DIR=/tmp/mathjax python3 desktop/scripts/assemble.py
desktop/scripts/package.sh        # desktop/build/ にインストーラーができる

# 画面の検査（Windows 以外でもできる）
cd desktop
cargo test --release --lib
cargo run --release --example serve &   # http://127.0.0.1:8790/
node tests/app.cjs        # 操作
node tests/formulas.cjs   # 全部の型と Lv6 の全問を1問ずつ開く
```

漸化式エンジンを更新するときは、`Cargo.toml` の `rev` を `recurrence/engine-lock.json` に合わせます。型が増えたときは、`cargo run --release --example variants > variants.txt` と `python3 recurrence/scripts/ids.py --variants variants.txt` で番号を付けます。

GitHub Actions の `Windows app` は、インストーラーを作り、Windows に入れて起動し、画面の検査をして、削除まで確かめます。インストーラーはその実行の Artifacts にあります。
