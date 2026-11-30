#!/usr/bin/env python3
"""Compare decoded packed bitfield handlers with the pinned Redis server."""

import json

from check import C1, check_redis, lean_cases


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    check_redis(
        lean_cases("PackedBitfieldsDifferential.lean"),
        reference,
        "--bitmap-default-roaring",
        "no",
    )


if __name__ == "__main__":
    main()
