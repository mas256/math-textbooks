# LaTeXの共通ビルド

全リポジトリのLaTeX原稿のビルドを一元管理します。呼び出す入口は [`.github/workflows/latex-build.yml`](../.github/workflows/latex-build.yml) です。TeX環境・組み方・検査・PDFの格納はここだけで決め、各リポジトリは数行の設定でこれを呼びます。

ビルドは呼び出し側のリポジトリのGitHub Actionsで動きます。非公開の原稿・PDF・ログが、このリポジトリに出ることはありません。

## 2つの動作

| 動作 | 指定 | 組むもの | PDFの行き先 |
|---|---|---|---|
| 既定 | なし | 変更に関係する文書(`\documentclass` のある `.tex`) | 原稿と同じフォルダーにコミット |
| 教科書(例外) | `book` に入口の `.tex` | その1冊 | 成果物(Artifact)。ReleaseとPagesの処理が受け取る |

どちらもTeX Live 2026(2026-12-27版のDockerイメージをdigestで固定)を使います。イメージは [`scripts/toolchain.env`](scripts/toolchain.env) にだけ書いてあり、digestは Actions の **Show LaTeX image digest** で調べられます。

## 呼び出し方

### 既定

```yaml
on:
  push:
    branches: [main]
permissions:
  contents: write
concurrency:
  group: build-${{ github.ref }}
jobs:
  build:
    uses: mas256/math-textbooks/.github/workflows/latex-build.yml@main
```

- 文書に関わるファイルは、原稿自身と、同じフォルダー以下の部品・図です。PDFがない文書と、PDFを組んだ後に関わるファイルが変わった文書だけを組みます。共通の部品を文書より上のフォルダーに置いたときと、TeX環境を変えたときは、Actionsから手動で実行すると全文書を組み直します。
- PDFをコミットするのは既定ブランチを組んだときだけです。プルリクエストなどでは成果物として保存します。
- 一部の文書が失敗しても、組めた文書は格納します。失敗した文書のPDFは前回のまま残り、実行は失敗として表示されます。文書ごとの結果は実行結果のSummaryに出ます。
- `\today` とPDFの日時には、その文書に関わるファイルの最終コミット日時を使います。原稿が同じならPDFも同じになり、余分なコミットは増えません。
- 原稿を消すか改名すると、自動で格納した古いPDFも消します。手で置いたPDFには触りません。
- `\includesvg` を `inkscape=false` で使う文書には、変換済みの図(`svg-inkscape/`)を用意します。
- pLaTeXの制約で、名前に日本語を含む図は読めません。図の名前を英数字にするか、upLaTeXを使います。

### 教科書

```yaml
permissions:
  contents: read
jobs:
  latex:
    uses: mas256/math-textbooks/.github/workflows/latex-build.yml@main
    with:
      book: main.tex
      engine: uplatex
```

ほかに `ref`(ビルド対象のコミット)、`artifact-name`、`retention-days` を指定できます。

未解決の参照、重複したラベル、フォントにない文字、フォントの埋め込み、原ノ味フォントの使用はどの本でも検査します。その本だけの検査は、呼び出し側の次のスクリプトに書きます。なければ飛ばします。

- `scripts/ci-before-build.sh`: 組む前
- `scripts/ci-after-build.sh`: 組んだ後。`out/` に追加したPDFも成果物に入ります

成果物には `main.pdf`、追加のPDF、`fonts.txt`、コミットとSHA-256を記録した `build-info.json` が入ります。

## エンジンの決め方

上から順に当てはまったものを使います。リポジトリ内の `.latexmkrc` は読みません。

1. 教科書の `engine`
2. 原稿の `% !TEX program = uplatex` の行
3. `ltjs` 系の文書クラス、`luatexja`・`fontspec` があれば LuaLaTeX
4. 文書クラスに `uplatex` の指定があれば upLaTeX
5. それ以外は pLaTeX

## 変更するとき

`main` の変更は、呼び出し側すべての次のビルドから効きます。プルリクエストにすると、**Test LaTeX build** が `tests/` の原稿で両方の動作を確かめます。
