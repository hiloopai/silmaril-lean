#!/usr/bin/env python3
"""Generate a standalone Explorer row for the joint worked fixture."""

import argparse
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    args = parser.parse_args()
    fixture = Path(__file__).resolve().parent
    repo = fixture.parents[2]
    artifacts = {}
    for role, name, media in [
        ("source", "field-cast.c", "text/x-c"),
        ("ail", "field-cast.ail.sexp", "text/x-lisp"),
        ("core", "field-cast.core.sexp", "text/x-lisp"),
        ("target", "field-cast.layout.sexp", "text/x-lisp"),
        ("scalar", "field-cast.scalar.sexp", "text/x-lisp"),
        ("origins", "field-cast.origins.sexp", "text/x-lisp"),
        ("results", "results.tsv", "text/tab-separated-values"),
    ]:
        data = ((fixture if role == "source" else args.generated) / name).read_bytes()
        artifacts[role] = {
            "path": (fixture / name).relative_to(repo).as_posix(),
            "sha256": hashlib.sha256(data).hexdigest(),
            "size": len(data),
            "media": media,
        }
    manifest = {
        "schema": "silmaril.compiler-explorer.problem/1",
        "id": "compact-layout-scalar--field-cast",
        "title": "Compact C: read a signed int member and narrow to unsigned char",
        "direction": "imported",
        "artifacts": artifacts,
        "context": {
            "abi": {"id": "cerberus-lp64", "version": "Cerberus b3e11ea3 DefaultImpl LP64"},
            "source_model": {"family": "cerberus-ail", "version": "Project.Shapes.C.FrontendAil"},
            "target_model": {"family": "compact-layout-scalar", "version": "LayoutScalar.run"},
        },
        "view": {
            "source": "source",
            "target": "target",
            "alternatives": {
                "source": [{"role": "ail", "label": "Typed Ail"}, {"role": "core", "label": "Core"}],
                "target": [
                    {"role": "scalar", "label": "Scalar continuation"},
                    {"role": "origins", "label": "Source origins"},
                    {"role": "results", "label": "Seeded execution results"},
                ],
            },
        },
        "fragments": [],
        "edges": [],
        "obligations": [],
    }
    print(json.dumps(manifest, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
