"""Check release registration and optionally the DWARF 5 errata inventory.

Run from the repository root. The optional path is a local copy of the
pinned, uncompressed committee HTML. Nothing is fetched or written.
"""
import argparse
import hashlib
import re
import subprocess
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


def check_evidence():
    guide = Path("docs/ssa/dwarf/features.md").read_text()
    repo = "https://github.com/hiloopai/silmaril-lean/"
    pins = re.findall(re.escape(repo) + r"tree/([a-f0-9]{40})/Silmaril/Dwarf\)", guide)
    if len(pins) != 1:
        raise SystemExit("Expected one full review commit")
    base = pins[0]
    subprocess.run(["git", "merge-base", "--is-ancestor", base, "HEAD"], check=True)
    rows = [s for s in guide.splitlines() if s.startswith("| [#")]
    if not rows:
        raise SystemExit("Missing release evidence")
    for row in rows:
        links = re.findall(re.escape(repo) + r"blob/([a-f0-9]{40})/(Silmaril/Dwarf/[^)]+\.lean)", row)
        if len(links) != 2 or links[0][0] != links[1][0]:
            raise SystemExit("Expected a theorem and test pinned to one commit in " + row)
        subprocess.run(["git", "merge-base", "--is-ancestor", links[0][0], base], check=True)
        for rev, path in links:
            subprocess.run(["git", "cat-file", "-e", f"{rev}:{path}"], check=True)
    print(f"Checked {len(rows)} release pairs at or before {base}.", flush=True)
    print("Topic changes between the review and HEAD", flush=True)
    subprocess.run(["git", "diff", "--name-only", base, "HEAD", "--",
                    "Silmaril/Dwarf", "Silmaril/Proofs/Dwarf"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--errata", type=Path)
    parser.add_argument("--evidence", action="store_true")
    args = parser.parse_args()
    check_headers()
    if args.errata is not None:
        check_errata(args.errata)
    if args.evidence:
        check_evidence()
