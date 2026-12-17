"""Can this Lean PR omit the helper tests? Never selects or excludes Lake inputs."""

import re
import subprocess


# Keep this list narrow. In particular corpus tests read Lean sources, and
# test_ci_targets reads tests/ssa/RVSDG*.lean. Neither belongs here.
MODULE = re.compile(
    rb"Silmaril/(Proofs/)?(SSA|Dwarf|Logic/Lem|Semantics/PwT|Formats/(Parquet|Feather))/.+\.lean"
)
COMPANION = re.compile(
    rb"docs/ssa/.+\.(md|tsv)|docs/projects/.+\.md|"
    rb"tests/ssa/[^/]+/(.+\.lean|names\.tsv)|tests/dwarf/.+\.lean"
)


def proof_only(diff):
    """Accept a complete NUL-delimited raw diff of ordinary additions and edits."""
    fields = diff.split(b"\0")
    if fields.pop() or len(fields) % 2:
        return False
    found = False
    for info, path in zip(fields[::2], fields[1::2]):
        if not re.fullmatch(rb":(000000|100644) 100644 [0-9a-f]+ [0-9a-f]+ [AM]", info):
            return False
        if MODULE.fullmatch(path):
            found = True
        elif not COMPANION.fullmatch(path):
            return False
    return found


if __name__ == "__main__":
    # Two trees, even in a sparse checkout. A rename includes its deletion,
    # and a missing parent or failed diff cannot authorize skipping helpers.
    diff = subprocess.check_output(
        ["git", "diff", "--raw", "-z", "--no-renames", "--ignore-submodules=none", "HEAD^1", "HEAD"]
    )
    raise SystemExit(0 if proof_only(diff) else 1)
