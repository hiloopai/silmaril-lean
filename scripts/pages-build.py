"""Build this repository's explicit dump roots together with the page generators."""

import os
import sys
import tomllib


if __name__ == "__main__":
    with open("silmaril.toml", "rb") as manifest:
        modules = tomllib.load(manifest).get("modules")
    # Never fall back to Lake's default targets when dump will use --no-build.
    if not isinstance(modules, list) or not modules or not all(
        isinstance(m, str) and m and not m.startswith("-") for m in modules
    ):
        sys.exit("pages requires an explicit list of modules in silmaril.toml")
    os.execvp("lake", ["lake", "build", "--wfail", *modules, *sys.argv[1:]])
