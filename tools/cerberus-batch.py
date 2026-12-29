"""Run independent, read-only Cerberus fixtures in small, ordered batches."""
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import sys


def run(command):
    return subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True)


def main(args):
    if "--" not in args or args[-1] == "--":
        sys.exit("usage: cerberus-batch.py [command ...] -- fixture ...")
    split = args.index("--")
    prefix, fixtures = args[:split], args[split + 1:]
    # Keep the same prebuilt recipes at every width. Make exports command-line
    # CHECK_JOBS; default to serial when no explicit wide budget was supplied.
    workers = 4 if int(os.environ.get("CHECK_JOBS", "1")) >= 8 else 1
    # Each fixture gets a fresh process. Report in Makefile order, join any
    # siblings on failure and never start a subsequent wave after an error.
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for start in range(0, len(fixtures), workers):
            wave = fixtures[start:start + workers]
            for result in pool.map(run, (prefix + [item] for item in wave)):
                sys.stdout.buffer.write(result.stdout)
                sys.stdout.buffer.flush()
                sys.stderr.buffer.write(result.stderr)
                sys.stderr.buffer.flush()
                if result.returncode:
                    return result.returncode if result.returncode > 0 else 128 - result.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
