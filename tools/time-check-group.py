"""Report advisory, overlapping Make group times. Start is end_s minus wall_s."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def report(clock, origin, groups):
    complete = 0
    for group in groups:
        try:
            start = (clock / f"{group}.start").lstat().st_mtime_ns
        except OSError:
            continue
        try:
            end = (clock / f"{group}.end").lstat().st_mtime_ns
        except OSError:
            yield f"make-group {group} status=incomplete"
            continue
        # Filesystem time can jump. Discard invalid intervals.
        if origin <= start <= end <= origin + 86400 * 10**9:
            yield (f"make-group {group} wall_s={(end - start) / 1e9:.3f} "
                   f"end_s={(end - origin) / 1e9:.3f} status=done")
            complete += 1
    if complete != len(groups):
        yield f"make-group warning partial timings ({complete}/{len(groups)} complete)"


def emit(lines):
    # Parallel tests may leave a line unterminated. A closed diagnostic
    # stream cannot change the result of the checks.
    try:
        os.write(2, ("\n" + "\n".join(lines) + "\n").encode())
    except OSError:
        return


def run(command):
    groups = command[command.index("CHECK_GROUP_BUILD=:") + 1:]
    try:
        scratch = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        clock = Path(scratch.name)
        origin = clock.stat().st_mtime_ns
    except OSError:
        emit(["make-group warning timing unavailable"])
        os.execvp(command[0], command)
    with scratch:
        # Run the existing scheduler once, retaining the pipe jobserver.
        rc = subprocess.call(command, close_fds=False,
                             env=dict(os.environ, SILMARIL_GROUP_CLOCK=str(clock)))
        emit(report(clock, origin, groups))
    return rc if rc >= 0 else 128 - rc


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
