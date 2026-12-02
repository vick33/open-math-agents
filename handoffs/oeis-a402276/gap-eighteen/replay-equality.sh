#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
run="$(mktemp -d)"
echo "Equality replay directory $run"
cd "$run"
python3 "$src"/cluster-frontier.py 18 815 23
python3 "$src"/cluster-equality-shards.py frontier-18-23.txt shards.txt 29 31 37 41
test "$(wc -l < shards.txt)" -eq 33
g++ -O3 -std=c++20 "$src"/cluster-optima.cpp -o enumerate
seq 0 32 | xargs -P "${JOBS:-1}" -I@ bash -c './enumerate 18 0 0 814 10 shards.txt "$1" > "shapes-$1.out" 2> "shapes-$1.log"' _ @
cat shapes-*.out | LC_ALL=C sort -u > actual.txt
gzip -dc "$src"/opt18-all-unique.txt.gz > expected.txt
cmp actual.txt expected.txt
python3 "$src"/verify-family.py ratio-check.tsv
cmp ratio-check.tsv "$src"/singular-ratios.tsv
echo "Verified all 256 reflection classes."
