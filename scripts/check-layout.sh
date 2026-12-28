#!/usr/bin/env bash
# Cheap textual layout checks until `sil` takes them over (docs/design.md):
# no `axiom` declarations, no `native_decide`, and no module importing another
# topic's Proofs/Raw tree from outside it.
set -euo pipefail
cd "$(dirname "$0")/.."
status=0
if [[ ! -f Silmaril.lean || ! -r Silmaril.lean ]]; then
  echo "error: missing or unreadable Silmaril.lean" >&2
  status=1
fi
# The layout scan emits NUL-separated candidates for the two locale-sensitive
# grep rules. With pipefail, errors from either side still fail the check.
python3 -I scripts/check-layout.py |
  xargs -0 -r bash -c '
    status=0
    if grep -nHE "^\s*(private |protected )?axiom " -- "$@"; then
      echo "error: axiom declarations are not allowed (policy.toml)" >&2; status=1
    elif [ "$?" -ne 1 ]; then status=1
    fi
    if grep -nHw native_decide -- "$@"; then
      echo "error: native_decide is not allowed" >&2; status=1
    elif [ "$?" -ne 1 ]; then status=1
    fi
    exit "$status"
  ' _ || status=1
# The generated format-language examples are up to date with the format modules (their names
# are public: lang_<term> definitions and formats.<module>.<term> languages).
python3 -I scripts/languages/format_examples.py --check || status=1
python3 -I scripts/check-function-imports.py || status=1
exit $status
