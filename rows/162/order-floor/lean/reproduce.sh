#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
env_dir=${FAMILY162_LEAN_ENV:-$src}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$env_dir"
lake env lean --version
python3 - <<'PY'
import json
from pathlib import Path
pin = '0df444a360eaa60ab8c11dca51a86af692955474'
manifest = json.loads(Path('lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib') == pin
print(f'Mathlib {pin}')
PY
LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
compiler=$(lake env which lean)
cp "$src"/{Compatibility,Incidence,Target,Controls,Reject}.lean "$tmp/"
cd "$tmp"
for name in Compatibility Incidence Target; do
    "$compiler" -o "$name.olean" "$name.lean"
done
"$compiler" Controls.lean | tee controls.log
grep -Fx "'solution' depends on axioms: [propext, Classical.choice, Quot.sound]" controls.log
if "$compiler" Reject.lean > reject.log 2>&1; then
    echo 'Incorrect acceptance of the negative control' >&2
    exit 1
fi
grep -Ei 'type mismatch' reject.log
printf '%s\n' 'RESULT: Family 162 theorem and rejection controls verified'
