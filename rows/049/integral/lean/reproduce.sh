#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
environment=${FAMILY049_LEAN_ENV:-"$source_dir"}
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

build -o "$build_dir/Integral.olean" "$source_dir/Integral.lean"
build "$source_dir/Controls.lean"
if build "$source_dir/RejectWrongValue.lean" >"$build_dir/negative.log" 2>&1; then
    printf '%s\n' 'The false critical value unexpectedly passed.' >&2
    exit 1
fi
grep -Fq 'unsolved goals' "$build_dir/negative.log"
grep -Fq '⊢ False' "$build_dir/negative.log"
printf '%s\n' 'RESULT: integral critical point, quotient isomorphism and stable obstruction proved; wrong value rejected'
