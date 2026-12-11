#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
env_dir=${FAMILY046_LEAN_ENV:-$source_dir}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B "$source_dir/render_relator_witnesses.py" > "$tmp/RelatorWitnesses.lean"
cmp "$source_dir/RelatorWitnesses.lean" "$tmp/RelatorWitnesses.lean"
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
LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
compiler=$(lake env which lean)
cp "$source_dir"/{Frattini,Relators,Margin,Port,Controls,RejectCutoff,RejectInverse}.lean "$tmp/"
cd "$tmp"
compile() {
    "$compiler" -o "$1.olean" "$1.lean"
}
(compile Frattini && compile RelatorWitnesses && compile Relators) &
frattini_pid=$!
compile Margin &
margin_pid=$!
frattini_result=0
margin_result=0
wait "$frattini_pid" || frattini_result=$?
wait "$margin_pid" || margin_result=$?
test "$frattini_result" = 0
test "$margin_result" = 0
compile Port
"$compiler" Controls.lean | tee control.log
grep -Fx "'Family046.exact_margin_and_frattini' depends on axioms: [propext, Classical.choice, Quot.sound]" control.log
for control in RejectCutoff RejectInverse; do
    if "$compiler" "$control.lean" > "$control.log" 2>&1; then
        printf 'Unexpected acceptance of %s\n' "$control" >&2
        exit 1
    fi
    grep -F 'Tactic `decide` proved that the proposition' "$control.log"
done
printf 'RESULT: Frattini basis checks, exact margin, least cutoff and threshold cells verified\n'
