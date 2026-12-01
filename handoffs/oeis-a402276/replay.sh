#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
python3 generate_bounds.py
python3 generate_shapes.py
cp ClusterTheorems.lean ClusterClassification.lean Cluster18Lower.lean cluster-audit/
cd cluster-audit
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for index in modules.txt class-modules.txt; do
  while read -r mod; do
    lean -j1 -M3400 -DautoImplicit=false -o "$mod.olean" "$mod.lean"
  done < "$index"
done
for mod in ClusterTheorems ClusterClassification Cluster18Lower; do
  lean -j1 -M3400 -DautoImplicit=false -o "$mod.olean" "$mod.lean"
done
