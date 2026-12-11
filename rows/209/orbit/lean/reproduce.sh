#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
env_dir=${FAMILY209_LEAN_ENV:-$source_dir}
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
cp "$source_dir"/{Orbit,Controls,RejectOrder20}.lean "$tmp/"
cd "$tmp"
LEAN_PATH=$(cd "$env_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$LEAN_PATH"
compiler=$(cd "$env_dir" && lake env which lean)
"$compiler" -o "$tmp/Orbit.olean" Orbit.lean
"$compiler" Controls.lean | tee controls.log
grep -Fx "'Family209.explicit_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]" controls.log
if "$compiler" RejectOrder20.lean > reject.log 2>&1; then
    printf 'The order-20 control unexpectedly compiled.\n' >&2
    exit 1
fi
grep -F '40 ∣ 20' reject.log
printf 'RESULT: explicit orbit, order 40 and false order 20 checked\n'
