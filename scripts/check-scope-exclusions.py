#!/usr/bin/env python3
"""Fail when a `make scope` exclusion covers a file Lake reads.

`cov-lake-cache scope --exclude GLOB` drops every changed file the glob matches (a Git
`:(top,glob)` pathspec) before it maps changes to targets, even a Lake configuration file, a
module, an included file or a `needs` input. An exclusion that covered one would silently drop the
targets that read it from pull request scope. This check keeps each exclusion true to
SCOPE_EXCLUDE's contract (files Lake never reads); any other file that is not a Lake input still
makes `make scope` select every target.

A file counts as read by Lake when it is:

- a Lake configuration or toolchain file (CONFIG), or anything under a `[[require]]` `path`;
- a module: a `.lean` file under a `lean_lib` or `lean_exe` `srcDir` (joined to the package's)
  whose module name a root (with its whole prefix, an over-approximation) or a Lake glob of that
  target matches (`A`: A; `A.*`: A and its submodules; `A.+`: its strict submodules);
- a `needs` input: an `input_file` path, or a file under an `input_dir` path that passes its
  `filter = { extension = [...] }` (any other filter keeps every file);
- named by `include_str` or `include_bytes` in a module, resolved from the module's directory,
  whether or not the file exists yet;
- named by any other path-like string literal outside comments in a module, resolved from the
  module's directory or the package root, when that path exists. This covers elaboration-time
  readers such as `wat3_files!`, `blake3_pages_def … from_file` and `#eval` file reads, which
  `cov-lake-cache` itself does not know (a change to their files selects every target). A literal
  naming a directory counts when an exclusion would cover a new file directly inside it. A file
  an executable reads only when it runs looks the same; accept it with `--allow`.

Paths that need not exist (configuration files, `needs` paths, included files, directory probes)
are matched by Git itself, through a scratch index, so they match as `cov-lake-cache` would.
A `lakefile.lean` cannot be modelled, so its presence fails the check.

`--allow PATH` accepts one known covered input; it fails once that path no longer needs it.
"""

import argparse
import os
import posixpath
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

CONFIG = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")
PROBE = "scope-probe"
# Every include, and every other string literal with a `.` or `/` and no space, quote or escape.
# One pattern: alternation inside it is fast, two `git grep -e` patterns are not.
LITERALS = r'include_(str|bytes)[[:space:]]*"[^"]*"|"[^"[:space:]\\]*[./][^"[:space:]\\]*"'
STRING_OR_COMMENT = re.compile(
    r'"(?:[^"\\]|\\.)*"|(?<![\w\'.!?])\'(?:[^\'\\\n]|\\[^\n]{1,10}?)\'|--[^\n]*|/-|-/', re.S)


def run_git(root, *args, env=None, input=None, ok=(0,)):
    proc = subprocess.run(["git", "-C", str(root), *args], capture_output=True, env=env,
                          input=input)
    if proc.returncode not in ok:
        raise SystemExit(f"git {' '.join(args[:2])} failed: {proc.stderr.decode(errors='replace')}")
    return proc.stdout.decode("utf-8", "replace")


def git(root, *args, **kwargs):
    """A Git command's NUL-separated output."""
    return [item for item in run_git(root, *args, **kwargs).split("\0") if item]


def grep(root, pattern):
    """(file, match) for each match of an extended regex in tracked `.lean` files; `-z` ends
    the file name with NUL and the match with a newline. No match is not an error."""
    out = run_git(root, "grep", "-zoE", pattern, "--", "*.lean", ok=(0, 1))
    return [tuple(line.split("\0", 1)) for line in out.split("\n") if "\0" in line]


def specs(globs):
    return [f":(top,glob){glob}" for glob in globs]


def listed(root, globs):
    """Tracked and untracked (not ignored) files these globs match, as one Git call."""
    if not globs:
        return set()
    return set(git(root, "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
                   *specs(globs)))


def matched(root, groups, paths):
    """For each group of globs, which of these repository paths (existing or not) Git's
    pathspecs for the group match. The paths go into scratch indexes, built once; a path that
    would clash with another as file and directory goes into a later one."""
    paths = {p for p in paths if p and p != "." and not p.startswith(("../", "/"))}
    found = [set() for _ in groups]
    if not paths or not any(groups):
        return found
    blob = git(root, "hash-object", "-t", "blob", "--stdin", input=b"")[0].strip()
    with tempfile.TemporaryDirectory() as tmp:
        layer = 0
        while paths:
            env = dict(os.environ, GIT_INDEX_FILE=os.path.join(tmp, f"probe{layer}"))
            info = "".join(f"100644 {blob}\t{p}\0" for p in sorted(paths)).encode()
            git(root, "update-index", "-z", "--index-info", env=env, input=info)
            present = set(git(root, "ls-files", "-z", env=env)) & paths
            if not present:
                raise SystemExit(f"cannot place {sorted(paths)[:3]} in a scratch index")
            for hits, globs in zip(found, groups):
                if globs:
                    hits |= set(git(root, "ls-files", "-z", "--", *specs(globs), env=env)) & present
            paths -= present
            layer += 1
    return found


def lake_glob(pattern, module):
    """Lake's module glob: `A.*` is A and its submodules, `A.+` its strict submodules."""
    if pattern.endswith(".*"):
        return module == pattern[:-2] or module.startswith(pattern[:-2] + ".")
    if pattern.endswith(".+"):
        return module.startswith(pattern[:-2] + ".")
    return module == pattern


def join(*parts):
    path = posixpath.normpath(posixpath.join(*parts))
    return "" if path == "." else path


def under(prefix, path):
    return prefix == "" or path.startswith(prefix + "/")


class Lake:
    """The parts of lakefile.toml that decide which repository files Lake reads."""

    def __init__(self, lakefile):
        package = lakefile.get("srcDir", ".")
        # Lake's defaults: a library's roots are its name, with or without globs; an
        # executable's root is its name.
        self.targets = [(lib["name"], join(package, lib.get("srcDir", ".")),
                         lib.get("roots", [lib["name"]]), lib.get("globs", []))
                        for lib in lakefile.get("lean_lib", [])]
        self.targets += [(exe["name"], join(package, exe.get("srcDir", ".")),
                          [exe.get("root", exe["name"])], [])
                         for exe in lakefile.get("lean_exe", [])]
        self.files = {join(item["path"]): f"`needs` input {item['name']}"
                      for item in lakefile.get("input_file", [])}
        self.dirs = [(join(item["path"]), extensions(item),
                      f"`needs` input directory {item['name']}")
                     for item in lakefile.get("input_dir", [])]
        self.dirs += [(join(item["path"]), None, f"path dependency {item.get('name', '?')}")
                      for item in lakefile.get("require", []) if "path" in item]
        self.owners = {}

    def owner(self, path):
        """The Lake target that can own this `.lean` file as a module, or None."""
        if path not in self.owners:
            self.owners[path] = None
            for name, src, roots, globs in self.targets:
                if path.endswith(".lean") and under(src, path):
                    module = path[len(src) + 1 if src else 0:-len(".lean")].replace("/", ".")
                    if any(module == r or module.startswith(r + ".") for r in roots) or \
                            any(lake_glob(g, module) for g in globs):
                        self.owners[path] = f"a module of Lake target {name}"
                        break
        return self.owners[path]

    def needs(self, path):
        if path in self.files:
            return self.files[path]
        for prefix, keep, why in self.dirs:
            if under(prefix, path) and (keep is None or posixpath.splitext(path)[1] in keep):
                return why
        return None

    def probes(self):
        """Paths that would be `needs` inputs, for exclusions that cover a directory's future
        files: each `input_file` and, per `input_dir`, a new file (with each kept extension)
        directly inside it and one level down."""
        paths = dict(self.files)
        for prefix, keep, why in self.dirs:
            for name in [PROBE] if keep is None else [PROBE + ext for ext in sorted(keep)]:
                for path in (join(prefix, name), join(prefix, PROBE, name)):
                    paths.setdefault(path, why)
        return paths


def extensions(item):
    """The extensions an `input_dir` keeps, or None when it keeps (or may keep) every file."""
    filt = item.get("filter")
    if isinstance(filt, dict) and set(filt) == {"extension"}:
        exts = filt["extension"]
        if isinstance(exts, list) and all(isinstance(ext, str) for ext in exts):
            return {f".{ext}" for ext in exts}
    return None


def code_strings(text):
    """String literals outside comments (nested block comments included) of a Lean source."""
    found, depth = set(), 0
    for token in STRING_OR_COMMENT.finditer(text):
        lexeme = token.group()
        if lexeme == "/-":
            depth += 1
        elif lexeme == "-/":
            depth = max(depth - 1, 0)
        elif depth == 0 and lexeme.startswith('"'):
            found.add(lexeme[1:-1])
    return found


def module_literals(root, lake, tracked):
    """(path, reason, module, literal) for paths that modules name: included files at any path,
    other literals when they name an existing file or (as a probe) directory."""
    dirs = {posixpath.dirname(p) for p in tracked}
    dirs |= {d for p in list(dirs) for d in parents(p)}
    out = []
    for source, match in grep(root, LITERALS):
        if not lake.owner(source):
            continue
        if match.startswith("include_"):
            literal = match.split('"')[1]
            out.append((join(posixpath.dirname(source), literal), f"included by {source}",
                        source, literal))
            continue
        literal = match[1:-1]
        for base in (posixpath.dirname(source), ""):
            path = join(base, literal)
            if path.startswith("../") or path == "..":
                continue
            if path in tracked:
                out.append((path, f"named by {source}", source, literal))
            elif path in dirs:
                out.append((join(path, PROBE), f"a file in {path}/, which {source} names",
                            source, literal))
    return out


def parents(path):
    while path:
        path = posixpath.dirname(path)
        yield path


def violations(root, globs):
    """(glob, path, reason) for each Lake input an exclusion covers."""
    if (root / "lakefile.lean").exists():
        return [("*", "lakefile.lean", "a Lake configuration this check cannot model")]
    lake = Lake(tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8")))
    covered = listed(root, globs)
    reads = {path: why for path in sorted(covered) if (why := lake.owner(path) or lake.needs(path))}
    virtual = dict.fromkeys(CONFIG, "a Lake configuration or toolchain file") | lake.probes()
    for path in matched(root, [globs], virtual)[0]:
        reads.setdefault(path, virtual[path])
    # Paths modules name count only when the literal is code, not a comment: lex just the
    # modules behind a covered candidate.
    tracked = set(git(root, "ls-files", "-z", "--cached", "--others", "--exclude-standard"))
    named = {}
    for path, why, source, literal in module_literals(root, lake, tracked):
        named.setdefault(path, []).append((why, source, literal))
    texts = {}
    for path in sorted((covered & set(named)) | matched(root, [globs], set(named))[0]):
        for why, source, literal in named[path]:
            if source not in texts:
                texts[source] = code_strings((root / source).read_text("utf-8", "replace"))
            if literal in texts[source]:
                reads.setdefault(path, why)
                break
    # Attribute each violation to the globs that cover it (only when there is one).
    hits = matched(root, [[glob] for glob in globs], set(reads)) if reads else []
    return [(glob, path, reads[path]) for glob, hit in zip(globs, hits) for path in sorted(hit)]


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--allow", action="append", default=[], metavar="PATH",
                        help="a Lake input an exclusion may cover (exact repository path)")
    parser.add_argument("globs", nargs="*", help="the SCOPE_EXCLUDE Git globs")
    args = parser.parse_args()
    allow = {posixpath.normpath(path) for path in args.allow}
    found = violations(args.root.resolve(), args.globs)
    status = 0
    for glob, path, why in found:
        if path not in allow:
            status = 1
            print(f"scope exclusion {glob!r} covers {path}, {why}: changing it would select no "
                  "target that reads it; narrow the exclusion", file=sys.stderr)
    for path in sorted(allow - {path for _, path, _ in found}):
        status = 1
        print(f"--allow {path}: no exclusion covers it as a Lake input any more; drop the "
              "allowance", file=sys.stderr)
    return status


if __name__ == "__main__":
    sys.exit(main())
