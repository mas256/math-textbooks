#!/usr/bin/env bash
# 固定したTeX Liveのコンテナを起動し、TeXのコマンドをその中で動かす入口をPATHに置く。
# 検査に使うPython・Node・popplerはランナー側で動くので、各教科書のスクリプトはそのまま使える。
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=toolchain.env
source "$here/toolchain.env"
workspace="${GITHUB_WORKSPACE:?}"
temp="${RUNNER_TEMP:?}"
container=latex-build-tex
commands=(latexmk platex uplatex lualatex pdflatex xelatex dvipdfmx pbibtex upbibtex bibtex
          mendex upmendex makeindex kpsewhich)

if ! command -v pdffonts > /dev/null || ! command -v rsvg-convert > /dev/null; then
  sudo apt-get update -qq
  sudo apt-get install -y -qq --no-install-recommends poppler-utils poppler-data librsvg2-bin > /dev/null
fi

docker pull -q "$IMAGE"
docker rm -f "$container" > /dev/null 2>&1 || true
mkdir -p "$temp/tex-home" "$temp/tex-bin"
# 作業場所をランナーと同じパスで見せる。組版に通信は要らない。
docker run -d --rm --name "$container" --network none --user "$(id -u):$(id -g)" \
  -e HOME="$temp/tex-home" -v "$workspace:$workspace" -v "$temp:$temp" -v /tmp:/tmp \
  "$IMAGE" sleep infinity > /dev/null

cat > "$temp/tex-bin/tex-in-container" <<SHIM
#!/usr/bin/env bash
exec docker exec -i -w "\$PWD" -e max_print_line -e SOURCE_DATE_EPOCH -e FORCE_SOURCE_DATE \\
  -e TEXINPUTS $container "\$(basename "\$0")" "\$@"
SHIM
chmod +x "$temp/tex-bin/tex-in-container"
for command in "${commands[@]}"; do
  ln -sf tex-in-container "$temp/tex-bin/$command"
done
echo "$temp/tex-bin" >> "$GITHUB_PATH"
echo "TEX_IMAGE=$IMAGE" >> "$GITHUB_ENV"
"$temp/tex-bin/uplatex" --version | sed -n 1p
