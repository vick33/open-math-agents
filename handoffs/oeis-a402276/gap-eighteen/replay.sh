#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
run="$(mktemp -d)"
echo "Replay directory $run"
mkdir "$run"/{upper,equality}
(cd "$src" && sha256sum -c SHA256SUMS)
(cd "$run/upper" && python3 "$src"/cluster-frontier.py 18 816 23)
(cd "$run/equality" && python3 "$src"/cluster-frontier.py 18 815 23)
g++ -O3 -std=c++17 "$src"/full-wheel23.cpp -o "$run"/wheel
"$run"/wheel "$run"/wheel23.txt
cmp "$run"/wheel23.txt "$run"/upper/frontier-18-23.txt
echo 'efbe29a923f575937934df0b40ec03ccc8a6aa78717c9217b07db5677ed094aa  frontier-18-23.txt' | (cd "$run"/upper && sha256sum -c -)
python3 "$src"/cluster-equality-check.py "$run"/upper/frontier-18-23.txt "$run"/equality/frontier-18-23.txt
g++ -O2 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all "$src"/cluster-charge-audit.cpp -o "$run"/audit
"$run"/audit
g++ -O3 -std=c++20 "$src"/cluster-high6.cpp -o "$run"/search
sed 12d "$run"/upper/frontier-18-23.txt > "$run"/other.txt
cd "$run"
check() {
  local name="$1" bound="$2" rows="$3"
  shift 3
  ./search 18 0 0 "$bound" 10 "$@" > "$name.out" 2> "$name.stats"
  test ! -s "$name.out"
  test "$(grep -c ^DONE_ROW "$name.stats")" -eq "$rows"
  grep -E "^done best $bound visits " "$name.stats"
}
check others 815 412 other.txt
check equality 814 412 other.txt
check hard 815 1 upper/frontier-18-23.txt 11
echo "Verified upper bound 815 and unique equality host."
