#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
work="${QW_CACHE:-$root/.cache}"
mkdir -p "$work"; work="$(realpath "$work")"
cd "$work"
bash "$root/scripts/bootstrap.sh"
export PATH="$work/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
cd CycleMathlib
# Fetch precisely all Mathlib imports appearing in the complete source closure.
mapfile -t imports < <(python - "$root/lean" <<'PY'
from pathlib import Path
import re,sys
print('\n'.join(sorted({x for p in Path(sys.argv[1]).glob('*.lean') for x in re.findall(r'^import (Mathlib[\w.]*)',p.read_text(),re.M)})))
PY
)
lake exe cache get "${imports[@]}"
export LEAN_PATH="$work/CycleMathlib/.lake/build/lib/lean:$(find "$work/CycleMathlib/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
tmp="$(mktemp -d "$work/affine-check.XXXXXX")"
export QW_JOBS="${QW_JOBS:-2}"
echo "Build outputs and logs: $tmp"
python "$root/scripts/build_dag.py" "$root/lean" "$tmp/compiled" --stock-check AffineAtomic WeightedSpectralWitness SaturatedSupport PairedMaster PairedSpectrum AffineTransfer | tee "$tmp/fresh-build.log"
grep -qx 'DONE 52' "$tmp/fresh-build.log"
python - "$tmp/compiled/logs" <<'PY'
from pathlib import Path
import re,sys
logs=Path(sys.argv[1]); reports=[]
for p in sorted(logs.glob('*.compile.log')):
    for line in p.read_text().splitlines():
        if 'depends on axioms' not in line: continue
        reports.append(line)
        a=re.search(r'\[([^]]*)\]',line)
        assert a and set(filter(None,(z.strip() for z in a[1].split(',')))) <= {'propext','Classical.choice','Quot.sound'},(p,line)
assert len(reports)==184,len(reports)
assert len(list(logs.glob('*.replay.log')))==52
print('PASS',len(reports),'standard-only axiom reports and 52 stock replays')
PY
