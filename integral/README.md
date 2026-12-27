# 積分の問題生成

公開ページ `/integral/` は、[積分エンジン](https://github.com/mas256/integral-problem-generator)（Rust）を WebAssembly にして、難易度1〜5の積分の問題をブラウザーの中でその場で作ります。画面の動きは[漸化式の問題生成](../recurrence/README.md)と同じで、共有モジュール [`practice/`](../practice/) にあります。

## 画面

- 1問出題：ヒント・答え・Equashare・TeX・リンクの5つのボタンと、下の帯の「印刷」。
- まとめて出題：難易度1・2・5を各2問、3・4を各4問の計14問を難易度順に出します（問題数は `model.mjs` の `BATCH_COUNTS`）。各問の下に同じ5つのボタンがあります。
- ヒントは、解法の操作を1つずつ示し、最後にこの問題の鍵になる式変形を示します。
- 「すべての難易度から」は、難易度1〜5を等確率で選びます。系統がその難易度にないときは出題できません。
- 出題した問題はこの端末（localStorage の `integral:history`、最大2000件）に記録してエンジンに渡し、出していないものから選びます。件数の確認と消去は「この問題生成について」にあります。
- 答えは、エンジンが導関数の照合と数値積分で検査したものです。Leanによる証明は画面では行いません。

### URL

| URL | 開くもの |
| --- | --- |
| `?problem=ID` | その1問（「リンク」ボタンがコピーする形） |
| `?batch=ID,ID,…` | 14問の組 |
| `?level=N` | 難易度Nの1問 |
| `#r=<base64url の Recipe>` | 以前のページのリンク。開くと `?problem=ID` に置き換えます |

保存した Recipe JSON は「保存した Recipe から問題を再現」に貼り付けて開けます。エンジンを更新して問題の範囲が変わると、以前の ID は見つからないことがあり、その場合は別の問題を出題して知らせます。

## エンジンの固定と更新

公開に使うエンジンは [`engine-lock.json`](engine-lock.json) の `revision`（コミット）と `version`（`Cargo.toml` の版）で固定します。Pages の公開と検査のときに `.github/actions/build-integral` がそのコミットを取得し、`scripts/build_site.py`（wasm-bindgen 0.2.105）でビルドして `integral/engine/` に置きます。`integral/engine/` は Git の管理対象外です。

更新するときは `engine-lock.json` の2つの値を書き換えて Push します（自動更新はありません）。エンジン側の wasm-bindgen の版が変わったときは、`build-integral` の版も合わせてください。

## 開発

```bash
git clone https://github.com/mas256/integral-problem-generator .integral-engine
git -C .integral-engine checkout "$(jq -r .revision integral/engine-lock.json)"
rustup target add wasm32-unknown-unknown
cargo install --locked wasm-bindgen-cli --version 0.2.105
(cd .integral-engine && python3 scripts/build_site.py)
rm -rf integral/engine && cp -R .integral-engine/site/engine integral/engine

node --test integral/tests/model.test.mjs
```

ブラウザー検査は、[漸化式の検査](../recurrence/README.md#開発)と同じ準備に加えて Equashare Web版を `equashare/` に置き、リポジトリのルートで `python3 -m http.server 8787` を起動してから `node integral/tests/browser.cjs` を実行します。漸化式と積分の2つのページに同じ操作を当てます。組み立てたサイトは `INTEGRAL_BASE_URL=http://127.0.0.1:8788/integral/` のように指定します。CDN に接続できない環境では、`MATHJAX_DIR` に MathJax の `package/` と `font/` を置いたディレクトリを指定します。
