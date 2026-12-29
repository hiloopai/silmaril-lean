#!/usr/bin/env -S python3 -IS
"""Share full-check setup with the SQLite ledger's byte-pinned drivers."""
import os
from pathlib import Path
import runpy
import sys


lake = os.environ["LAKE"] = os.environ.pop("SILMARIL_LEAF_LAKE")
if sys.argv[1:3] not in (["env", "lean"], ["env", "bash"]):
    # In particular, run every strict build with the original Lake.
    os.execvp(lake, [lake, *sys.argv[1:]])

# Make selects this adapter only with no inherited LEAN_PATH. Any entry
# set before Lake follows the workspace and toolchain. Replay shells
# that prepend scratch paths inside `lake env bash` still do so themselves.
setup = runpy.run_path(str(Path(__file__).with_name("fixture-env.py")))
env = setup["fixture_environment"]()
if scratch := os.environ.get("LEAN_PATH"):
    env["LEAN_PATH"] += os.pathsep + scratch
os.execvpe(sys.argv[2], sys.argv[2:], env)
