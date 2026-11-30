#!/usr/bin/env python3
"""Build the standalone explorer preview from a regenerated fixture directory."""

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

    def artifact(file, media):
        path = (args.generated / file) if file.endswith(".sexp") else fixture / file
        data = path.read_bytes()
        return {
            "path": (fixture / file).relative_to(repo).as_posix(),
            "sha256": hashlib.sha256(data).hexdigest(),
            "size": len(data),
            "media": media,
        }

    manifest = {
        "schema": "silmaril.compiler-explorer.problem/1",
        "id": "compact-layout--member",
        "title": "Compact layout: padded struct member",
        "direction": "imported",
        "artifacts": {
            "source": artifact("member.c", "text/x-c"),
            "target": artifact("member.sexp", "text/x-lisp"),
            "ail": artifact("member.ail.sexp", "text/x-lisp"),
            "core": artifact("member.core.sexp", "text/x-lisp"),
            "layout_origins": artifact("member.origins.sexp", "text/x-lisp"),
        },
        "context": {
            "abi": {"id": "cerberus-lp64", "version": "Cerberus b3e11ea3 DefaultImpl LP64"},
            "source_model": {"family": "cerberus-ail", "version": "Project.Shapes.C.FrontendAil"},
            "target_model": {"family": "compact-layout-lp64-v1", "version": "compact layout expression"},
        },
        "view": {
            "source": "source",
            "target": "target",
            "alternatives": {
                "source": [{"role": "ail", "label": "Typed Ail"}, {"role": "core", "label": "Core"}],
                "target": [{"role": "layout_origins", "label": "Compact origins"}],
            },
        },
        "fragments": [],
        "edges": [],
        "obligations": [],
    }
    print(json.dumps(manifest, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
