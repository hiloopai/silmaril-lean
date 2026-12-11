#!/usr/bin/env python3
"""Fail when a `make scope` exclusion covers a file Lake reads.

`cov-lake-cache scope --exclude GLOB` drops every changed file the glob matches before it maps
changes to targets, even a module, an `include_str` file or a `needs` input, so an exclusion that
covered one would silently drop the targets that read it from pull request scope. This check
keeps each exclusion true to SCOPE_EXCLUDE's contract (files Lake never reads); any other file
that is not a Lake input still makes `make scope` select every target.

It models the three inputs `cov-lake-cache scope` names, from lakefile.toml and tracked sources:

- modules: tracked `.lean` files under a `lean_lib` or `lean_exe` `srcDir` whose module name a
  root (with its whole prefix, an over-approximation) or a Lake glob of that target matches;
- included files: the string literal of every `include_str` and `include_bytes`, resolved from
  the including file's directory;
- `needs` inputs: each `input_file` path, and each tracked file under an `input_dir` path that
  passes its `filter = { extension = [...] }` (any other filter counts every file).

`--allow PATH` accepts one known covered input; it fails once that path no longer needs it.
"""

import argparse
import posixpath
import re
import subprocess
import sys
import tomllib
from pathlib import Path

INCLUDE = re.compile(r'\binclude_(?:str|bytes)\s*"((?:[^"\\]|\\.)*)"')


def git(root, *args):
    out = subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True).stdout
    return [path for path in out.decode("utf-8").split("\0") if path]


def covered(root, glob):
    """Tracked paths a Git glob from the repository root matches, as `cov-lake-cache` reads it."""
    return set(git(root, "ls-files", "-z", "--", f":(glob){glob}"))


def glob_match(glob, path):
    """Git glob semantics for a path Git may not track: `**` spans directories, `*` does not."""
    pattern, i = "", 0
    while i < len(glob):
        if glob.startswith("**/", i):
            pattern, i = pattern + "(?:.*/)?", i + 3
        elif glob.startswith("**", i):
            pattern, i = pattern + ".*", i + 2
        elif glob[i] == "*":
            pattern, i = pattern + "[^/]*", i + 1
        elif glob[i] == "?":
            pattern, i = pattern + "[^/]", i + 1
        else:
            pattern, i = pattern + re.escape(glob[i]), i + 1
    return re.fullmatch(pattern, path) is not None


def lake_glob(pattern, module):
    """Lake's module glob: `A` is A, `A.*` its submodules, `A.+` A and its submodules."""
    if pattern.endswith(".+"):
        return module == pattern[:-2] or module.startswith(pattern[:-2] + ".")
    if pattern.endswith(".*"):
        return module.startswith(pattern[:-2] + ".")
    return module == pattern


def module_owner(lakefile, path):
    """The Lake target that can own this `.lean` file as a module, or None."""
    # Lake's defaults: `roots` is the library's name, with or without `globs`.
    targets = [(lib["name"], lib.get("srcDir", "."), lib.get("roots", [lib["name"]]),
                lib.get("globs", [])) for lib in lakefile.get("lean_lib", [])]
    targets += [(exe["name"], exe.get("srcDir", "."), [exe.get("root", exe["name"])], [])
                for exe in lakefile.get("lean_exe", [])]
    for name, src, roots, globs in targets:
        src = posixpath.normpath(src)
        if src != "." and not path.startswith(src + "/"):
            continue
        module = (path if src == "." else path[len(src) + 1:])[:-len(".lean")].replace("/", ".")
        if any(module == root or module.startswith(root + ".") for root in roots) or \
                any(lake_glob(glob, module) for glob in globs):
            return name
    return None


def extension_filter(item):
    """The extensions an `input_dir` keeps, or None when it keeps (or may keep) every file."""
    filt = item.get("filter")
    if isinstance(filt, dict) and set(filt) == {"extension"}:
        return {f".{ext}" for ext in filt["extension"]}
    return None


def lake_reads(root, lakefile, paths):
    """Which of these paths Lake reads, each with the reason."""
    reads = {}
    for path in sorted(paths):
        if path.endswith(".lean") and (owner := module_owner(lakefile, path)):
            reads[path] = f"a module of Lake target {owner}"
    for item in lakefile.get("input_file", []):
        path = posixpath.normpath(item["path"])
        if path in paths:
            reads.setdefault(path, f"`needs` input {item['name']}")
    for item in lakefile.get("input_dir", []):
        prefix, keep = posixpath.normpath(item["path"]) + "/", extension_filter(item)
        for path in sorted(paths):
            if path.startswith(prefix) and (keep is None or posixpath.splitext(path)[1] in keep):
                reads.setdefault(path, f"`needs` input directory {item['name']}")
    return reads


def includes(root):
    """Files an `include_str` or `include_bytes` names, each with its including file."""
    found = {}
    for source in git(root, "grep", "-lzE", r"include_(str|bytes)", "--", "*.lean"):
        text = (root / source).read_text(encoding="utf-8", errors="replace")
        for literal in INCLUDE.findall(text):
            path = posixpath.normpath(posixpath.join(posixpath.dirname(source), literal))
            found.setdefault(path, f"included by {source}")
    return found


def violations(root, globs):
    """(glob, path, reason) for each Lake input an exclusion covers."""
    lakefile = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    included = includes(root)
    found = []
    for glob in globs:
        paths = covered(root, glob)
        # `needs` paths and included files may be untracked or generated: match them by name.
        paths |= {item["path"] for item in lakefile.get("input_file", [])
                  if glob_match(glob, posixpath.normpath(item["path"]))}
        reads = lake_reads(root, lakefile, paths)
        for path, why in included.items():
            if path in paths or glob_match(glob, path):
                reads.setdefault(path, why)
        found += [(glob, path, why) for path, why in sorted(reads.items())]
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--allow", action="append", default=[], metavar="PATH",
                        help="a Lake input an exclusion may cover (exact path)")
    parser.add_argument("globs", nargs="*", help="the SCOPE_EXCLUDE Git globs")
    args = parser.parse_args()
    found = violations(args.root.resolve(), args.globs)
    status = 0
    for glob, path, why in found:
        if path not in args.allow:
            status = 1
            print(f"scope exclusion {glob!r} covers {path}, {why}: changing it would select no "
                  "target that reads it; narrow the exclusion", file=sys.stderr)
    for path in sorted(set(args.allow) - {path for _, path, _ in found}):
        status = 1
        print(f"--allow {path}: no exclusion covers it as a Lake input any more; drop the "
              "allowance", file=sys.stderr)
    return status


if __name__ == "__main__":
    sys.exit(main())
