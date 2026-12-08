#!/bin/sh
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
PACKAGE=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
PAPER_CHECK="$SCRIPT_DIR/check_spectral_bellman_independent.py"

cd "$PACKAGE"
audit=Audit.lean
case "${1-}" in
  "") ;;
  --require-main)
    if [ ! -f Codimension/MainResults.lean ]; then
      printf '%s\n' 'The unconditional main proof module Codimension/MainResults.lean is missing.' >&2
      exit 1
    fi
    audit=scripts/AuditMain.lean
    ;;
  *) printf '%s\n' 'Usage: scripts/replay.sh [--require-main]' >&2; exit 2 ;;
esac

printf '%s\n' '== Pinned Lean package build =='
lake build

printf '%s\n' '== Audit and transitive-axiom check =='
audit_output=$(mktemp "$PACKAGE/.lake/tpz-audit.XXXXXX")
generated=
cleanup() {
  rm -f "$audit_output"
  [ -z "$generated" ] || rm -f "$generated"
}
trap cleanup EXIT HUP INT TERM
if ! lake env lean "$audit" >"$audit_output"; then
  cat "$audit_output" >&2
  exit 1
fi
python3 - "$audit_output" "$audit" <<'PY'
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
audit = Path(sys.argv[2]).read_text()
expected = set(re.findall(r"^#print axioms[ \t]+(\S+)", audit, re.MULTILINE))
records = re.findall(
    r"'([^'\n]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
    output,
    re.DOTALL,
)
found = {name for name, _ in records}
if not expected or found != expected or len(records) != len(expected):
    raise SystemExit(
        f"Audit record mismatch. Missing: {sorted(expected - found)}. "
        f"Unexpected: {sorted(found - expected)}."
    )

allowed = {"propext", "Classical.choice", "Quot.sound"}
unexpected = {}
for declaration, body in records:
    axioms = {name.strip() for name in body.replace("\n", " ").split(",") if name.strip()}
    extras = axioms - allowed
    if extras:
        unexpected[declaration] = sorted(extras)
if unexpected:
    for declaration, extras in unexpected.items():
        print(f"Unexpected transitive axioms for {declaration}: {', '.join(extras)}", file=sys.stderr)
    raise SystemExit(1)
print(f"Checked {len(records)} audited declarations; no axioms outside {', '.join(sorted(allowed))}.")
PY

printf '%s\n' '== Independent rational replay =='
python3 "$PAPER_CHECK"

printf '%s\n' '== Regenerated Bernstein proof comparison =='
generated=$(mktemp "$PACKAGE/.lake/tpz-bernstein.XXXXXX")
python3 scripts/generate_bernstein_replay.py > "$generated"
diff -u Codimension/BernsteinReplay.lean "$generated"
printf '%s\n' 'Generated Lean source matches Codimension/BernsteinReplay.lean.'
