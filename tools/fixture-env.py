"""Share root Lake setup, not processes or build results, across prebuilt fixtures."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


SNAPSHOT = "SILMARIL_FIXTURE_ENV"


def resolve(root, lake):
    # Use a private file so nothing Lake prints can corrupt the snapshot.
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "environment.json"
        capture = ("import json, os, pathlib, sys; "
                   "pathlib.Path(sys.argv[1]).write_text(json.dumps(dict(os.environ)))")
        subprocess.run([lake, "env", sys.executable, "-I", "-S", "-c", capture, str(path)],
                       cwd=root, check=True)
        return json.loads(path.read_text())


def run_groups(lake, command):
    # Pass only Lake's changes to the Lean children. Make, host-side hooks and
    # scratch-workspace builds keep their own environment and jobserver.
    env = resolve(".", lake)
    changes = {k: v for k, v in env.items() if os.environ.get(k) != v}
    removed = sorted(os.environ.keys() - env.keys())
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "lake.json"
        path.write_text(json.dumps([changes, removed]))
        return subprocess.call(command, env={**os.environ, SNAPSHOT: str(path)}, close_fds=False)


def fixture_environment():
    env = os.environ.copy()
    changes, removed = json.loads(Path(env.pop(SNAPSHOT)).read_text())
    for key in removed:
        env.pop(key, None)
    env.update(changes)
    return env


if __name__ == "__main__":
    if sys.argv[1] == "--groups":
        status = run_groups(sys.argv[2], sys.argv[3:])
        sys.exit(status if status >= 0 else 128 - status)
    os.execvpe(sys.argv[1], sys.argv[1:], fixture_environment())
