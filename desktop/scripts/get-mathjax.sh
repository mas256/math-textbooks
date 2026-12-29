#!/usr/bin/env bash
# Puts MathJax and its font in the given folder, for scripts/assemble.py.
set -euo pipefail
mkdir -p "$1/font" && cd "$1"
npm pack --silent mathjax@4.0.0 @mathjax/mathjax-newcm-font@4.0.0
sha256sum --check <<'SUMS'
56fc233d745e887349a8af9cb3c6cfc2280e169a98c3853578b83049d16b272a  mathjax-4.0.0.tgz
7818eecfd7612e0965b60b754ab75e21cd8c0ce03ccc681910fe172b28747432  mathjax-mathjax-newcm-font-4.0.0.tgz
SUMS
tar xzf mathjax-4.0.0.tgz
tar xzf mathjax-mathjax-newcm-font-4.0.0.tgz -C font
