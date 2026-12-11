#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
lake_env=${FAMILY172_LEAN_ENV:-"$source_dir"}
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT

cd -- "$lake_env"
compiler=$(lake env which lean)
version=$("$compiler" --version)
mathlib_rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
printf '%s\nMathlib %s\n' "$version" "$mathlib_rev"
[[ "$version" == 'Lean (version 4.33.1,'* ]]
[[ "$mathlib_rev" == '0df444a360eaa60ab8c11dca51a86af692955474' ]]
export LEAN_PATH="$build_dir:$(lake env printenv LEAN_PATH)"

build() {
    "$compiler" --root="$source_dir" -j 2 -DautoImplicit=false -DwarningAsError=true "$@"
}

for module in RotationObstruction Controls; do
    build -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
if build "$source_dir/RejectWrongWeight.lean" >"$build_dir/negative.log" 2>&1; then
    printf '%s\n' 'The wrong-weight proof unexpectedly passed.' >&2
    exit 1
fi
grep -Fq 'error: unsolved goals' "$build_dir/negative.log"
grep -Fxq '⊢ False' "$build_dir/negative.log"
printf '%s\n' 'Wrong-weight theorem rejected with a False goal.'
printf '%s\n' 'RESULT: rotation moments and arbitrary tensor coefficient obstruction; wrong weight rejected'
