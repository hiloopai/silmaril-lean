#!/usr/bin/env python3
"""Decide whether a pull request that the workflow's `paths` filter selected may skip the
cold SQLite strict replay.

It may skip only when every changed path in the merge diff is neither a known replay
input nor anything else the filter selects, except new Lean modules or README.md
files (mode 100644, valid module path) under MODULE_DIRS that the replay does not read. The
replay runs when any changed path, inside or outside the filter, is:
- Lake configuration, the manifest or the toolchain;
- a Lean module in the replay's import closure at the base or at the head: the
  modules `roots.txt` names and everything they import;
- a file a closure module names in a string literal (`include_bytes`,
  `kbytes_def … from_file`), or a `needs` input of a library holding one;
- under DRIVERS: the replay's workflow, drivers, recipes, fixtures and pins;
- a file, or a directory at least two levels deep, that a non-Markdown file
  under DRIVERS names by path (the scripts the drivers run and the data they read);
- under MODULE_DIRS, unless it is such an addition.

DRIVERS and MODULE_DIRS repeat the workflow's `paths` filter, plus the word-diamond
fixture the replay also runs. A rename is a deletion and an addition, so both names
are checked. Both trees are read through Git, so the number of changed files does
not matter. Any error, unexpected diff entry or unparsable configuration runs the
replay.

`--check-built LOG` keeps `roots.txt` complete: it fails when the replay's log
shows Lake building a workspace module outside the closure.
"""

import argparse
import json
import os
import posixpath
import re
import subprocess
import sys
import tomllib

ROOTS = "tools/sqlite-replay-ledger/roots.txt"
DRIVERS = [
    ".github/workflows/sqlite-replay-ledger.yml",
    "tools/sqlite-*/**",
    "tools/compiler-explorer/Replay.lean",
    "scripts/sqlite-pure-batch-a/**",
    "corpus/**/sqlite/**",
    "examples/sqlite-source-spec/**",
    "tests/cfront/word-diamond/**",
]
MODULE_DIRS = [
    "Silmaril/**/*Sqlite*/**",
    "Silmaril/**/LeafBundle/**",
    "Silmaril/**/PureLeaf/**",
    "Silmaril/**/TranslationRecord/**",
]
CONFIG = ["lean-toolchain", "lake-manifest.json", "lakefile.*", "lake-*"]

PATH = r"[A-Za-z0-9_.@+-]+(/[A-Za-z0-9_.@+-]+)+"
HEADER_IMPORT = re.compile(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?[\w.'«»]+\s*(?:--.*)?")
IMPORT_LIKE = re.compile(r"\s*(?:(?:public|private|meta)\s+)*import\b")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.'«»]+)", re.M)
STRING = re.compile(r'"([^"\n\\]{1,400})"')
BUILT = re.compile(r"\bBuilt ([\w.'«»]+)")


def matches(path, globs):
    for pattern in globs:
        regex = re.escape(pattern).replace(r"\*\*/", "(?:.*/)?").replace(r"\*\*", ".*")
        if re.fullmatch(regex.replace(r"\*", "[^/]*"), path, re.DOTALL):
            return True
    return False


class Tree:
    """The files of one revision, read through one `git cat-file` process."""

    def __init__(self, rev, root="."):
        self.rev, self.root, self.cache = rev, root, {}
        out = subprocess.run(["git", "-C", root, "ls-tree", "-r", "-z", "--name-only", rev],
                             check=True, capture_output=True).stdout
        self.paths = set(out.decode().split("\0")) - {""}
        self.git = subprocess.Popen(["git", "-C", root, "cat-file", "--batch"],
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def read(self, path):
        if path not in self.cache:
            self.git.stdin.write(f"{self.rev}:{path}\n".encode())
            self.git.stdin.flush()
            header = self.git.stdout.readline().split()
            if len(header) != 3:
                raise ValueError(f"cannot read {path} at {self.rev}")
            self.cache[path] = self.git.stdout.read(int(header[2]) + 1)[:-1].decode(errors="replace")
        return self.cache[path]

    def close(self):
        self.git.stdin.close()
        self.git.wait()
        self.git.stdout.close()


def show(text):
    """Untrusted text (paths, log names, errors) as one inert JSON string: no line break, no
    `::` workflow command, and nothing that closes the summary's code block or forms HTML."""
    quoted = json.dumps(str(text), ensure_ascii=True)
    for char in "`~<>&:":
        quoted = quoted.replace(char, f"\\u{ord(char):04x}")
    return quoted


def named(tree):
    """Files, and directories at least two levels deep, that the drivers' text names by path."""
    specs = [":(glob)" + g for g in DRIVERS] + [":(exclude,glob)**/*.md"]
    run = subprocess.run(["git", "-C", tree.root, "grep", "-I", "-z", "-o", "-E", PATH, tree.rev, "--"] + specs,
                         capture_output=True)
    if run.returncode not in (0, 1):
        raise ValueError(f"git grep failed: {run.stderr.decode(errors='replace')}")
    dirs = {"/".join(p.split("/")[:n]) for p in tree.paths for n in range(2, p.count("/") + 1)}
    found = set()
    for line in run.stdout.decode(errors="replace").splitlines():
        source, _, token = line.removeprefix(tree.rev + ":").partition("\0")
        for candidate in (token, posixpath.join(posixpath.dirname(source), token)):
            candidate = posixpath.normpath(candidate)
            if candidate in tree.paths or candidate in dirs:
                found.add(candidate)
    return found


def roots(tree):
    if ROOTS not in tree.paths:
        return set()
    return {line.strip() for line in tree.read(ROOTS).splitlines()
            if line.strip() and not line.startswith("#")}


def lake_glob(module, pattern):
    if pattern.endswith(".+"):
        return module.startswith(pattern[:-1])
    if pattern.endswith(".*"):
        return module == pattern[:-2] or module.startswith(pattern[:-1])
    return module == pattern


def modules(tree, config):
    """Each workspace module's file, for every library and executable source directory."""
    targets = config.get("lean_lib", []) + config.get("lean_exe", [])
    src_dirs = sorted({t.get("srcDir", ".").strip("/") or "." for t in targets} | {"."})
    found = {}
    for path in sorted(tree.paths):
        for src in src_dirs:
            prefix = "" if src == "." else src + "/"
            if path.endswith(".lean") and path.startswith(prefix):
                name = path[len(prefix):-5].replace("/", ".")
                if found.setdefault(name, path) != path:
                    raise ValueError(f"module {show(name)} maps to {show(found[name])} and {show(path)}")
    return found


def check_header(path, text):
    """Fail on an import line in the header that the import pattern does not read."""
    comment = False
    for line in text.split("\n"):
        stripped = line.strip()
        if comment:
            comment = "-/" not in stripped
        elif stripped.startswith("/-"):
            comment = "-/" not in stripped[2:]
        elif not stripped or stripped.startswith("--") or stripped in ("module", "prelude"):
            continue
        elif IMPORT_LIKE.match(line):
            if not HEADER_IMPORT.fullmatch(line):
                raise ValueError(f"unrecognized import in {show(path)}: {show(line)}")
        else:
            return


def closure(tree, start):
    """The closure's module names and files, and the other files its modules read."""
    config = tomllib.loads(tree.read("lakefile.toml"))
    files_of = modules(tree, config)
    seen, stack = set(), sorted(start)
    while stack:
        module = stack.pop().replace("«", "").replace("»", "")
        if module in seen or module not in files_of:
            continue
        seen.add(module)
        check_header(files_of[module], tree.read(files_of[module]))
        stack.extend(IMPORT.findall(tree.read(files_of[module])))
    lean = {files_of[m] for m in seen}
    read = set()
    for path in lean:
        for literal in set(STRING.findall(tree.read(path))):
            for candidate in (posixpath.join(posixpath.dirname(path), literal), literal):
                if posixpath.normpath(candidate) in tree.paths:
                    read.add(posixpath.normpath(candidate))
    inputs = {i["name"]: i["path"] for i in config.get("input_file", []) + config.get("input_dir", [])}
    for lib in config.get("lean_lib", []):
        if lib.get("needs") and any(lake_glob(m, g) for m in seen for g in lib.get("globs", [])):
            read.update(inputs.get(need, need) for need in lib["needs"])
    return seen, lean, read


RAW = re.compile(r":(\d{6}) (\d{6}) [0-9a-f]+ [0-9a-f]+ ([ADMT])")
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def parse(out):
    """`git diff --no-renames --raw -z` output as (status, path, new mode) triples."""
    fields = out.split("\0")
    if fields.pop() != "" or len(fields) % 2:
        raise ValueError("unexpected git diff output")
    changes = []
    for header, path in zip(fields[::2], fields[1::2]):
        entry = RAW.fullmatch(header)
        if not entry:
            raise ValueError(f"unexpected git diff entry {show(header)} for {show(path)}")
        changes.append((entry[3], path, entry[2]))
    return changes


def new_module_file(status, path, mode):
    """A new regular Lean module or README.md on a valid module path."""
    stem, extension = posixpath.splitext(path)
    return (status == "A" and mode == "100644"
            and (extension == ".lean" or posixpath.basename(path) == "README.md")
            and all(MODULE_NAME.fullmatch(part) for part in stem.split("/")))


def decide(changes, base, head):
    """The reasons the change needs the replay; empty when it may skip it."""
    start = roots(base) | roots(head)
    if not start:
        raise ValueError(f"{ROOTS} names no module")
    _, base_lean, base_read = closure(base, start)
    _, head_lean, head_read = closure(head, start)
    lean, read = base_lean | head_lean, base_read | head_read
    script = named(base) | named(head)
    reasons, skippable = [], 0
    for status, path, mode in changes:
        if matches(path, CONFIG):
            reasons.append(f"{status} {show(path)}: Lake configuration, manifest or toolchain")
        elif path in lean:
            reasons.append(f"{status} {show(path)}: in the replay's import closure")
        elif any(path == f or path.startswith(f.rstrip("/") + "/") for f in read):
            reasons.append(f"{status} {show(path)}: read by a module in the replay's closure")
        elif matches(path, DRIVERS):
            reasons.append(f"{status} {show(path)}: replay workflow, driver, recipe, fixture or pin")
        elif any(path == f or path.startswith(f + "/") for f in script):
            reasons.append(f"{status} {show(path)}: named by a replay driver")
        elif matches(path, MODULE_DIRS):
            if new_module_file(status, path, mode):
                skippable += 1
            else:
                reasons.append(f"{status} {show(path)}: in a replay module directory")
    if not skippable and not reasons:
        reasons.append("no new module or README.md under the filter explains why the workflow ran")
    return reasons


def route(base, head, root="."):
    out = subprocess.run(["git", "-C", root, "diff", "--no-renames", "--raw", "-z", base, head],
                         check=True, capture_output=True).stdout.decode()
    trees = Tree(base, root), Tree(head, root)
    try:
        return decide(parse(out), *trees)
    finally:
        for tree in trees:
            tree.close()


def check_built(log, rev="HEAD", root="."):
    """The workspace modules the log shows Lake building, and those outside the closure."""
    tree = Tree(rev, root)
    try:
        workspace = modules(tree, tomllib.loads(tree.read("lakefile.toml")))
        built = {m for m in BUILT.findall(log) if m in workspace}
        if not built:
            raise ValueError("the log shows no workspace module built")
        seen, _, _ = closure(tree, roots(tree))
    finally:
        tree.close()
    return built, sorted(built - seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", default="HEAD^1")
    parser.add_argument("--head", default="HEAD")
    parser.add_argument("--root", default=".")
    parser.add_argument("--check-built", metavar="LOG")
    args = parser.parse_args()
    if args.check_built:
        with open(args.check_built, errors="replace") as log:
            built, outside = check_built(log.read(), args.head, args.root)
        if outside:
            print(f"The replay built modules outside the import closure of {ROOTS}; add the modules"
                  " the drivers build to it:", *map(show, outside), sep="\n  ")
            return 1
        print(f"All {len(built)} workspace modules the replay built are in the closure of {ROOTS}.")
        return 0
    print(f"Changes from {args.base} to {args.head}:")
    try:
        reasons = route(args.base, args.head, args.root)
    except Exception as error:  # noqa: BLE001 - any failure selects the replay
        reasons = [f"Routing failed, so the replay runs: {show(repr(error))}"]
    for reason in reasons[:50]:
        print(reason)
    if len(reasons) > 50:
        print(f"… and {len(reasons) - 50} more")
    full = bool(reasons)
    print("The strict replay runs." if full else
          "Skipping strict replay. Only unread new modules or README.md files changed under its filter.")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write(f"full={str(full).lower()}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
