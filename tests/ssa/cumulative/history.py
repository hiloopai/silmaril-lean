"""Check the Git pins between the probe and split editions of SSA-v2."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PINS = HERE / "split-pins.tsv"
SHA = "d24e9095ec478b97cd647bb01fcbf883e5bb11019e90f83a80907d84e00c9655"
OFFLINE = dict(os.environ, GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1",
               GIT_NO_REPLACE_OBJECTS="1")


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, env=OFFLINE, text=True).splitlines()


def history(repo=None):
    """Return the first commit of each Lean tree, starting at the previous edition."""
    data = PINS.read_bytes()
    if sha256(data).hexdigest() != SHA:
        raise ValueError("Changed split edition history")
    rows = [row.split("\t") for row in data.decode().splitlines()]
    if rows[0] != (HERE / "probe-pins.tsv").read_text().splitlines()[-1].split("\t"):
        raise ValueError("Expected to start at the last probe pin")
    if repo is not None:
        # Git objects suffice. No manuscript blob or checkout is needed.
        parents = git(repo, "rev-list", "--reverse", "--parents", rows[0][0] + ".." + rows[-1][0])
        if parents != [cur[0] + " " + prev[0] for prev, cur in zip(rows, rows[1:])]:
            raise ValueError("Different intervening history")
        for commit, lean, notes in rows:
            if git(repo, "rev-parse", commit + ":lean", commit + ":notes") != [lean, notes]:
                raise ValueError("Different Git trees at " + commit)
    return {c[:8]: c for i, (c, lean, _) in enumerate(rows)
            if i == 0 or rows[i - 1][1] != lean}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local SSA-v2 Git store")
    for pin in history(parser.parse_args().repo).values():
        print(pin)
