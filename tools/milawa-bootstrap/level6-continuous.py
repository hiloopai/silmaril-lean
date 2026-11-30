#!/usr/bin/env python3
"""Run the outstanding Level 6 controls as continuous standalone streams."""

import argparse
from pathlib import Path

import first_switch as first
import level5
import level6

CASES = {
    "missing-fidelity": "  The fidelity claim has not been proven",
    "predecessor-control": "  The proof was rejected",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("work", type=Path, help="empty external scratch directory")
    parser.add_argument("--context", type=Path, required=True, help="pinned Level 4 repair inputs")
    parser.add_argument("--checked-level3", type=Path, help="verified local #5891 Level 3 handoff")
    args = parser.parse_args()
    try:
        env = first.runtime_environment()
        work = first.workspace(args.work)
        level6.audit(args.milawa.resolve(), work, args.context.resolve())
        if args.checked_level3:
            image, start = level6.stage_level3(work, args.checked_level3.resolve())
        else:
            first.build_kernel(args.milawa.resolve(), work, env)
            image, start = "base", 1
        stream = work / f"level6-{args.case}.events"
        first.expect_digest(stream, level6.pins()["streams"][stream.name])
        level5.check(work, image, args.case, stream.read_bytes().splitlines()[start - 1:],
                     env, start, status=1, verdict=CASES[args.case])
        print(f"Verified the continuous {args.case} rejection and exact ordered commands from {start}",
              flush=True)
    except (OSError, ValueError) as error:
        parser.exit(1, f"milawa continuous Level 6 control: {error}\n")


if __name__ == "__main__":
    main()
