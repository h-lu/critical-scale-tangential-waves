#!/bin/sh
# Offline verification and builds. Run from the extracted source directory.
set -eu
cd "$(dirname "$0")"
root=$(pwd -P)
export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1

integrity() {
    sha256sum -c --quiet SHA256SUMS
    echo "SHA-256 manifest verified"
    python3 -E -B scripts/inputs.py
}

primary() {
    python3 -E -B scripts/crest_moments.py
    python3 -E -B scripts/crest_boxes.py
    python3 -E -B scripts/section_cone.py --compare data/section-cone.tsv
    python3 -E -B scripts/period_check.py data/wave.txt
    echo "Exact rational comparisons for Appendix C.1 follow"
    python3 -E -B scripts/margins.py
}

alternate() {
    python3 -E -B scripts/crest_dual.py
    python3 -E -B scripts/section_averages.py
    python3 -E -B scripts/period_balls.py data/wave.txt
}

compile_tex() {
    mkdir -p "$root/build"
    (
        cd "$1"
        latexmk -norc -pdf -interaction=nonstopmode -no-shell-escape \
            -halt-on-error -file-line-error -outdir="$root/build" "$2.tex"
    )
    if grep -aE '(^!|[Ww]arning:.*(undefined|multiply defined)|Overfull|Missing character:)' \
            "$root/build/$2.log"; then
        echo "Please inspect build/$2.log" >&2
        exit 1
    fi
    echo "Built build/$2.pdf"
}

if [ "$#" -gt 1 ]; then
    echo "Use one command at a time" >&2
    exit 2
fi

case ${1:-check} in
    check)     integrity ;;
    margins)   integrity; python3 -E -B scripts/margins.py ;;
    primary)   integrity; primary ;;
    alternate) integrity; alternate ;;
    pdf)       compile_tex paper main ;;
    note)      compile_tex . Verification ;;
    all)       integrity; primary; alternate; compile_tex paper main; compile_tex . Verification ;;
    *) echo "Usage: ./verify.sh [check|margins|primary|alternate|pdf|note|all]" >&2
       exit 2 ;;
esac
