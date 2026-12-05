"""Recognize additive Lake tool registrations outside the Life source checkout."""

import json
import os
import re
import subprocess
import sys
import tomllib


def git(*args: str, input: bytes | None = None) -> bytes:
    return subprocess.run(["git", *args], input=input, capture_output=True, check=True).stdout


def only_adds_standalone_exes(base: str) -> bool:
    # Compare the actual test merge to its base parent. Unknown input runs the cold check.
    if (
        not re.fullmatch(r"[0-9a-f]{40}", base)
        or git("rev-parse", "HEAD^1").strip().decode() != base
    ):
        return False
    if os.path.lexists("lakefile.lean") or os.path.lexists("tools"):
        return False
    if git("config", "--bool", "core.sparseCheckout").strip() != b"true":
        return False

    changed = git("diff", "--name-only", "--no-renames", "-z", base, "HEAD", "--")
    if b".github/workflows/life-universality.yml" in changed.split(b"\0"):
        return False
    in_checkout = git("sparse-checkout", "check-rules", "-z", input=changed)
    # The proof workflow invokes Lake directly, independently of the Makefile.
    if set(in_checkout.rstrip(b"\0").split(b"\0")) not in (
        {b"lakefile.toml"}, {b"lakefile.toml", b"Makefile"}
    ):
        return False

    before = git("show", f"{base}:lakefile.toml").decode()
    after = git("show", "HEAD:lakefile.toml").decode()
    old_config = tomllib.loads(before)
    if os.path.islink("lakefile.toml") or old_config.get("srcDir", ".") != ".":
        return False

    # Elide only literal, three-field additions. Check the parsed tables as well so
    # a similar-looking block inside a TOML string cannot affect the comparison.
    block = re.compile(
        r'^(?:#[^\n]*\n)?\[\[lean_exe\]\]\nname = "([a-z][a-z0-9-]*)"\n'
        r'root = "([A-Z][a-zA-Z0-9]*)"\nsrcDir = "(tools/[a-z][a-z0-9-]*)"\n\n',
        re.MULTILINE,
    )
    new_config = tomllib.loads(after)
    old_text = json.dumps(old_config, ensure_ascii=False)
    added: list[dict[str, str]] = []

    def remove_new_exe(match: re.Match[str]) -> str:
        name, root, src_dir = match.groups()
        if name in old_text or root in old_text:
            return match[0]
        added.append({"name": name, "root": root, "srcDir": src_dir})
        return ""

    if block.sub(remove_new_exe, after) != before or not added:
        return False
    new_exes = new_config.pop("lean_exe", [])
    old_exes = old_config.pop("lean_exe", [])
    return (
        new_config == old_config
        and [exe for exe in new_exes if exe not in added] == old_exes
        and [exe for exe in new_exes if exe in added] == added
    )


if __name__ == "__main__":
    try:
        sys.exit(0 if only_adds_standalone_exes(sys.argv[1]) else 1)
    except (OSError, ValueError, TypeError, subprocess.CalledProcessError) as exc:
        print(f"Life source scope could not be determined ({exc}); running full check.", file=sys.stderr)
        sys.exit(1)
