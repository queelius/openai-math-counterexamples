#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
environment=${FAMILY059_LEAN_ENV:-"$source_dir"}
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT

python3 "$source_dir/render_witness.py" >"$build_dir/RelationData.lean"
cmp "$build_dir/RelationData.lean" "$source_dir/RelationData.lean"
cd -- "$environment"
compiler=$(lake env which lean)
version=$("$compiler" --version)
revision=$(git -C .lake/packages/mathlib rev-parse HEAD)
printf '%s\nMathlib %s\n' "$version" "$revision"
[[ "$version" == 'Lean (version 4.33.1,'* ]]
[[ "$revision" == '0df444a360eaa60ab8c11dca51a86af692955474' ]]
export LEAN_PATH="$build_dir:$(lake env printenv LEAN_PATH)"

build() {
    "$compiler" --root="$source_dir" -j 1 -DautoImplicit=false -DwarningAsError=true "$@"
}

for module in ProductCertificate RelationData Witness Controls; do
    build -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
if build "$source_dir/RejectChangedExponent.lean" >"$build_dir/negative.log" 2>&1; then
    printf '%s\n' 'The changed-exponent proof unexpectedly passed.' >&2
    exit 1
fi
grep -Fq 'false = true' "$build_dir/negative.log"
grep -Fq 'is false' "$build_dir/negative.log"
printf '%s\n' 'RESULT: both exact finite products kernel-checked; changed exponent rejected'
