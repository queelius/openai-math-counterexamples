#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
env_dir=${FAMILY050_LEAN_ENV:-$source_dir}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$env_dir"
lake env lean --version
python3 - <<'PY'
import json
revision = "0df444a360eaa60ab8c11dca51a86af692955474"
with open("lake-manifest.json") as source:
    packages = json.load(source)["packages"]
assert next(package["rev"] for package in packages if package["name"] == "mathlib") == revision
print(f"Mathlib {revision}")
PY
cp "$source_dir"/{Bidegrees,Gluing,Port,Controls,RejectRange}.lean "$tmp/"
cd "$tmp"
LEAN_PATH=$(cd "$env_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$LEAN_PATH"
compiler=$(cd "$env_dir" && lake env which lean)
for module in Bidegrees Gluing Port; do
    "$compiler" -o "$tmp/$module.olean" "$module.lean"
done
"$compiler" Controls.lean | tee controls.log
grep -Fx "'Family050.exact_gluing_and_bidegrees' depends on axioms: [propext, Classical.choice, Quot.sound]" controls.log
if "$compiler" RejectRange.lean > reject.log 2>&1; then
    printf 'The relaxed-range control unexpectedly compiled.\n' >&2
    exit 1
fi
grep -F 'Tactic `decide` proved that the proposition' reject.log
printf 'RESULT: exact gluing exponent and all-even-degree bidegrees checked\n'
