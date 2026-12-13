#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
pdflatex -interaction=nonstopmode -halt-on-error TxGraffiti1.tex
pdflatex -interaction=nonstopmode -halt-on-error TxGraffiti1.tex
rm -f TxGraffiti1.aux TxGraffiti1.log TxGraffiti1.out
echo "Built $(pwd)/TxGraffiti1.pdf"
