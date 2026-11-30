#!/usr/bin/env bash
# Run with the path to the project's pinned Formal Conjectures checkout.
set -euo pipefail
formal=$(cd "${1:?pass the path to the pinned Formal Conjectures checkout}" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
repo=$(git -C "$source_dir" rev-parse --show-toplevel)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir "$build/OMAStatements"
cp "$repo/statements/opg-pebbling-a-cartesian-product.lean" "$build/OMAStatements/S_opg_pebbling_a_cartesian_product.lean"
cp "$source_dir/PebblingCartesian.lean" "$build/"
cd "$formal"
lake env bash -c '
  set -e
  build=$1
  export LEAN_PATH="$build:$LEAN_PATH"
  lean -R "$build" -o "$build/OMAStatements/S_opg_pebbling_a_cartesian_product.olean" "$build/OMAStatements/S_opg_pebbling_a_cartesian_product.lean"
  lean -R "$build" -o "$build/PebblingCartesian.olean" "$build/PebblingCartesian.lean"
  lean -R "$build" --stdin <<EOF
import PebblingCartesian
#print axioms PebblingProgress.covers_iff_flow
#print axioms PebblingProgress.product_bound
#print axioms PebblingProgress.dominating_pair
#print axioms PebblingProgress.clique_product_order
#print axioms PebblingProgress.one_dominating_bound
#print axioms PebblingProgress.full_column
#print axioms PebblingProgress.large_clique
#print axioms PebblingProgress.clique_ge_twice
EOF
' verify "$build"

