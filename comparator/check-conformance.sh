#!/usr/bin/env bash
# Offline pre-flight for the comparator gate. It does not replace the
# leanprover/comparator run, which checks that Challenge and Solution state the
# same thing and re-checks the proofs with nanoda and the Lean kernel
# (see comparator/README.md).
#
# Two steps for each group comparator/<Group>/:
#   1. Build the group library (Challenge and Solution).
#   2. Axiom audit: the `#print axioms` closure of every theorem must be a subset
#      of {propext, Classical.choice, Quot.sound}.
#
# Usage:
#   comparator/check-conformance.sh             # all groups
#   comparator/check-conformance.sh Headline    # only this group
set -euo pipefail

# To add a group, add its name to this list.
ALL_GROUPS=(Headline)

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [[ "$#" -gt 0 ]]; then SELECTED=("$@"); else SELECTED=("${ALL_GROUPS[@]}"); fi

for g in "${SELECTED[@]}"; do
  if [[ ! -d "comparator/$g" ]]; then
    echo "unknown group: $g (there is no directory comparator/$g)" >&2
    exit 2
  fi
done

FAILED=()
TOTAL=0

for g in "${SELECTED[@]}"; do
  AUDIT="comparator/$g/axiom-audit.lean"
  NAMES="$(grep -cE '^#print axioms' "$AUDIT" || true)"
  fail=0

  echo "== $g: building Challenge / Solution =="
  if ! lake build "$g"; then
    echo "FAIL[$g]: the group library did not build." >&2
    FAILED+=("$g")
    continue
  fi

  echo "== $g: axiom audit ($NAMES theorems) =="
  if ! OUT="$(lake env lean "$AUDIT" 2>&1)"; then
    echo "FAIL[$g]: $AUDIT did not elaborate:" >&2
    echo "$OUT" >&2
    FAILED+=("$g")
    continue
  fi
  echo "$OUT"

  # Every axiom name between the brackets must be on the permitted list.
  # Reports can span several lines, so join them first.
  BAD="$(echo "$OUT" | tr '\n' ' ' | grep -oE 'depends on axioms: \[[^]]*\]' \
    | sed -e 's/.*\[//' -e 's/\]//' | tr ',' '\n' | tr -d ' ' \
    | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  if [[ -n "$BAD" ]]; then
    echo "FAIL[$g]: axioms that are not permitted: $BAD" >&2
    fail=1
  fi

  GOT="$(echo "$OUT" | grep -cE 'depends on axioms|does not depend on any axioms' || true)"
  if [[ "$NAMES" -eq 0 || "$GOT" -ne "$NAMES" ]]; then
    echo "FAIL[$g]: expected $NAMES axiom reports (at least one), got $GOT." >&2
    fail=1
  fi

  if [[ "$fail" -ne 0 ]]; then
    FAILED+=("$g")
    continue
  fi
  TOTAL=$((TOTAL + NAMES))
  echo "OK[$g]: $NAMES theorems build and use permitted axioms only."
done

if [[ "${#FAILED[@]}" -ne 0 ]]; then
  echo "FAIL: ${#FAILED[@]} of ${#SELECTED[@]} groups failed: ${FAILED[*]}" >&2
  exit 1
fi

echo "OK: $TOTAL comparator theorems in ${#SELECTED[@]} group(s) build and use only"
echo "    propext, Classical.choice, Quot.sound."
echo "    That Challenge and Solution state the same thing is checked by leanprover/comparator."
