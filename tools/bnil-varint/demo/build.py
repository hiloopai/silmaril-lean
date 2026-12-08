"""Assemble the offline lesson using only the Python standard library."""

import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
SCRIPTS = "ink bits trace projection wide reasoning score player lab".split()


def assemble():
    evidence = (HERE / "evidence.json").read_text(encoding="utf-8")
    data = json.loads(evidence)
    v = data["verification"]
    events = sum(len(row["events"]) for row in data["cases"])
    if (len(data["cases"]), len(v["tiers"]), v["trials"], v["events"], events) != (37, 3, 111, 2199, 733):
        raise ValueError("The lesson needs the complete replay corpus")
    def read(name):
        return (SRC / name).read_text(encoding="utf-8")

    page = read("page.html")
    parts = {
        "style": read("style.css"),
        "transcript": read("transcript.html"),
        "script": "\n".join(read(name + ".js") for name in SCRIPTS),
        # Keep even an emitted </script> in the JSON text node.
        "evidence": evidence.replace("<", r"\u003c"),
    }
    for name, content in parts.items():
        marker = f"@@{name}@@"
        if page.count(marker) != 1:
            raise ValueError(f"expected exactly one {marker} in the template")
        page = page.replace(marker, content)
    return page.encode("utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if index.html is stale")
    target = HERE / "index.html"
    html = assemble()
    if parser.parse_args().check:
        if target.read_bytes() != html:
            raise SystemExit("index.html differs from the sources. Run build.py")
    else:
        target.write_bytes(html)
    print(f"index.html matches the sources ({len(html):,} bytes)")
