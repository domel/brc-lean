#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
lean --version | grep -q "version 4[.]36[.]0,"
lean --version
lake build
lake env lean Regression.lean
lake exe brc-demo

audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Quot.sound", "Classical.choice"}
expected = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
public = {"BRC." + n for f in Path("BRC").rglob("*.lean")
          for n in re.findall(r"^theorem (\S+)", f.read_text(), re.M)}
if set(expected) != public | {"BRC.certify"}:
    raise SystemExit("Audit list does not match the public theorem inventory")
seen = []
report = Path(sys.argv[1]).read_text()
pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
for line in report.splitlines():
    match = re.fullmatch(pattern, line)
    if not match:
        raise SystemExit(f"Unexpected audit output: {line}")
    name, dependencies = match.groups()
    seen.append(name)
    if dependencies:
        unexpected = set(map(str.strip, dependencies.split(","))) - allowed
        if unexpected:
            raise SystemExit(f"{name}: unexpected axioms {sorted(unexpected)}")
if not expected or seen != expected or len(seen) != len(set(seen)):
    raise SystemExit("Audit must report each requested theorem exactly once in order")

sources = sorted(Path("BRC").glob("**/*.lean")) + sorted(Path(".").glob("*.lean"))
for path in sources:
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", line):
            raise SystemExit(f"{path}:{number}: forbidden Lean source token")
print(f"Verified the axioms of {len(seen)} declarations and scanned {len(sources)} project sources.")
PY
