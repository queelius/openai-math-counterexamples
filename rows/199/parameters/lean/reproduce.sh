#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
environment=${FAMILY199_LEAN_ENV:-"$source_dir"}
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT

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

for module in Seed Dual DualZero Classification Controls; do
    build -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
if build "$source_dir/RejectOneExact.lean" >"$build_dir/negative.log" 2>&1; then
    printf '%s\n' 'The false exactness claim unexpectedly passed.' >&2
    exit 1
fi
grep -Fq 'contradiction' "$build_dir/negative.log"
grep -Fq 'exactAt' "$build_dir/negative.log"
printf '%s\n' 'RESULT: exact seed strata and zero-parameter dual proved; false exactness rejected'
