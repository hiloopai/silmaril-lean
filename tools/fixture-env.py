"""Share root Lake setup, not processes or build results, across prebuilt fixtures."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


SNAPSHOT = "SILMARIL_FIXTURE_ENV"


def resolve(root, lake, *, env=None, timeout=None):
    # Use a private file so nothing Lake prints can corrupt the snapshot.
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "environment.json"
        capture = ("import json, os, pathlib, sys; "
                   "pathlib.Path(sys.argv[1]).write_text(json.dumps(dict(os.environ)))")
        subprocess.run([lake, "env", sys.executable, "-I", "-S", "-c", capture, str(path)],
                       cwd=root, check=True, env=env, timeout=timeout)
        return json.loads(path.read_text())


def write_snapshot(lake, path):
    """Write the root environment delta to a new file in a private directory."""
    # Pass only Lake's changes to the Lean children. Make, host-side hooks and
    # scratch-workspace builds keep their own environment and jobserver.
    env = resolve(".", lake)
    changes = {k: v for k, v in env.items() if os.environ.get(k) != v}
    removed = sorted(os.environ.keys() - env.keys())
    with path.open("x") as stream:
        json.dump([changes, removed], stream)


def run_groups(lake, command):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "lake.json"
        write_snapshot(lake, path)
        return subprocess.call(command, env={**os.environ, SNAPSHOT: str(path)}, close_fds=False)


def root_environment(root, lake, *, env=None, timeout=None):
    """Reuse full-check setup, or resolve once for a standalone fixture driver."""
    if (os.environ if env is None else env).get(SNAPSHOT):
        return fixture_environment(env)
    return resolve(root, lake, env=env, timeout=timeout)


def fixture_environment(env=None):
    env = (os.environ if env is None else env).copy()
    changes, removed = json.loads(Path(env.pop(SNAPSHOT)).read_text())
    for key in removed:
        env.pop(key, None)
    env.update(changes)
    return env


if __name__ == "__main__":
    if sys.argv[1] == "--snapshot":
        write_snapshot(sys.argv[2], Path(sys.argv[3]))
        sys.exit(0)
    if sys.argv[1] == "--groups":
        status = run_groups(sys.argv[2], sys.argv[3:])
        sys.exit(status if status >= 0 else 128 - status)
    os.execvpe(sys.argv[1], sys.argv[1:], fixture_environment())
