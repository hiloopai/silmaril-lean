"""Check release registration and optionally the DWARF 5 errata inventory.

Run from the repository root. The optional path is a local copy of the
pinned, uncompressed committee HTML. Nothing is fetched or written.
"""
import argparse
import hashlib
import re
from pathlib import Path


def check_headers():
    root = Path("Silmaril/Dwarf")
    headers = {p for name in ("Defs.lean", "Thms.lean") for p in root.rglob(name)}
    pending = [root.with_suffix(".lean")]
    public = set()
    while pending:
        path = pending.pop()
        if path in public:
            continue
        public.add(path)
        imports = re.findall(r"^public import (Silmaril\.Dwarf\.\S+)", path.read_text(), re.M)
        pending.extend(Path(name.replace(".", "/") + ".lean") for name in imports)

    missing = headers - public
    if missing:
        names = ", ".join(map(str, sorted(missing)))
        raise SystemExit(f"Missing from aggregate: {names}")
    proofs = sum(p.name == "Thms.lean" for p in headers)
    print(f"Registered {len(headers)} public headers including {proofs} theorem headers.")


def check_errata(path):
    guide = Path("docs/ssa/dwarf/errata.md").read_text()
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if f"HTML | `{digest}`" not in guide:
        raise SystemExit("Errata input does not match the documented HTML digest")
    issues = set(re.findall(r"issues/(\d{6}\.\d+)\.html", raw.decode()))
    listed = set(re.findall(r"\b\d{6}\.\d+\b", guide))
    if not issues or issues != listed:
        raise SystemExit(f"Errata mismatch. Missing {sorted(issues - listed)}, extra {sorted(listed - issues)}")
    print(f"Inventory matches all {len(issues)} distinct IDs in the pinned snapshot.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--errata", type=Path)
    args = parser.parse_args()
    check_headers()
    if args.errata is not None:
        check_errata(args.errata)
