#!/bin/bash
# Run the pinned reference binary in parse-only mode (`wax format`) on each path read from
# stdin. Prints `ACCEPT path` or `REJECT path offset message` (the first JSON diagnostic).
set -u
wax=${WAX:?set WAX to the pinned wax-linux-x86_64 binary}
while IFS= read -r f; do
  out=$(timeout 10 "$wax" format --color=never --error-format=json "$f" 2>&1 >/dev/null)
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "ACCEPT $f"
  else
    python3 -I -c '
import json, sys
f, rc, text = sys.argv[1], sys.argv[2], sys.argv[3]
for line in text.splitlines():
    try:
        d = json.loads(line)
    except ValueError:
        continue
    msg = d.get("message", "").replace("\n", " ").strip()
    print("REJECT %s %s %s" % (f, d.get("startOffset", -1), msg))
    break
else:
    print("REJECT %s -1 exit %s" % (f, rc))
' "$f" "$rc" "$out"
  fi
done
