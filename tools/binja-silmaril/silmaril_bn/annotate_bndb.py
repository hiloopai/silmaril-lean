"""Local Commercial headless entry point."""

import argparse
from pathlib import Path
import subprocess

from .annotator import annotate_views, reset_artifact_cache
from .runner import find_elf_staged, run_file, run_layout
from .schema import PARSE_TREE, load_document, normalize


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--json", type=Path, help="load an existing Silmaril sidecar")
    source.add_argument("--parser", help="path to the native silmaril-parse executable")
    source.add_argument("--elf-staged", help="use the legacy ELF layout exporter")
    parser.add_argument("--out", type=Path, required=True, help="new Binary Ninja .bndb")
    args = parser.parse_args(argv)
    if args.out.suffix.lower() != ".bndb" or args.out.exists():
        parser.error("--out must be a new .bndb file")

    try:
        import binaryninja as bn
    except ModuleNotFoundError as exc:
        if exc.name != "binaryninja":
            raise
        parser.error("Use the Python API from a licensed Binary Ninja Commercial installation")

    try:
        if args.json:
            data = load_document(args.json)
        elif args.elf_staged:
            data = run_layout(args.binary, find_elf_staged(args.elf_staged, args.binary))
        else:
            data = run_file(args.binary, args.parser)
        artifact = normalize(data)
        email = artifact.schema == PARSE_TREE and artifact.format == "email"
        try:
            if email:
                from .eml_view import install_document, open_email
                view = open_email(args.binary, data)
            else:
                view = bn.load(str(args.binary))
            if view is None:
                raise ValueError("No BinaryView was created")
        except Exception as exc:
            # Binary Ninja raises a plain Exception if it cannot construct a view.
            raise ValueError(f"Binary Ninja could not load {args.binary}: {exc}") from exc
        with view as bv:
            try:
                if email:
                    install_document(bv, data)
                else:
                    annotate_views(bv, data)
                if not bv.create_database(str(args.out)):
                    raise ValueError(f"Could not save {args.out}")
            finally:
                reset_artifact_cache()
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"Silmaril: {exc}\n")
    print(args.out)
    return 0
