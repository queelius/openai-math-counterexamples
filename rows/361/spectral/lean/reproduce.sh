#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
environment=${FAMILY361_LEAN_ENV:-"$source_dir"}
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT

python3 "$source_dir/render_rows.py" "$source_dir/../certificate.json" "$build_dir/Data.lean"
cmp "$source_dir/Data.lean" "$build_dir/Data.lean"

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

for module in Prefix Row Data Port; do
    build -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
build "$source_dir/Controls.lean"
if build "$source_dir/RejectExtra.lean" >"$build_dir/negative.log" 2>&1; then
    printf '%s\n' 'The extra partial-group vector unexpectedly passed.' >&2
    exit 1
fi
if ! grep -Fq 'Tactic `decide` failed for proposition' "$build_dir/negative.log"; then
    cat "$build_dir/negative.log" >&2
    exit 1
fi
printf '%s\n' 'RESULT: all 249 explicit degrees, low-degree bound, exact surplus and rejecting control checked'
