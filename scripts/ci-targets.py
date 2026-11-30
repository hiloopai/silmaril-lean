#!/usr/bin/env python3
"""Split a Lake target list into arguments for the prove worker.

RunRequest caps each argument at 4096 characters (silmaril-lean#752).
Keep target boundaries and order so the worker can reconstruct CHECK_TARGETS.
"""

import argparse
import sys

LIMIT = 4096


def chunks(targets, limit=LIMIT):
    chunk = []
    size = 0
    for target in targets:
        width = len(target.encode("utf-8"))
        if width > limit:
            raise ValueError(f"target exceeds the {limit}-byte argument limit: {target!r}")
        if chunk and size + 1 + width > limit:
            yield " ".join(chunk)
            chunk = []
            size = 0
        size += bool(chunk) + width
        chunk.append(target)
    if chunk:
        yield " ".join(chunk)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", help="space-separated targets from make scope")
    args = parser.parse_args()
    try:
        parts = list(chunks(args.targets.split()))
    except ValueError as error:
        parser.error(str(error))
    for part in parts:
        print(part)


if __name__ == "__main__":
    sys.exit(main())
