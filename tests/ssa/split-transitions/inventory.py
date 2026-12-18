"""Status, source blobs and compiler owners for Neel Krishnaswami's f590ad4c split."""

from collections import Counter
from hashlib import sha1
from pathlib import Path
import re

from transition_port import API, BASE, DIRECT, HERE, IMPL, INPUTS, MAP, NS, PIN, POOL, core, owners, path, prior, split
from split import cmds

BETWEEN = "cded94f3ba98fe329721d6cbf8d9779d12993309"
OWNERS = HERE / "owners.tsv"
COMMANDS = HERE / "commands.tsv"
require = prior.require


def tsv(rows):
    return "".join("\t".join(row) + "\n" for row in rows).encode()


def library(root, hidden):
    files = {f: f.read_bytes() for d in (root, hidden) for f in path(d + ".Thms").parent.rglob("*.lean")}
    manifest = tsv((p.as_posix(), prior.digest(data)) for p, data in sorted(files.items()))
    return {p: data for p, data in files.items() if "Thread" in p.parts}, prior.digest(manifest)


def entries(files):
    table = []
    for p, data in files.items():
        if p.stem not in {"Defs", "Thms"}:
            continue
        for block in re.split(r"(?=^(?:structure|theorem|def) )", data.decode(), flags=re.M)[1:]:
            tag, n = block.split(maxsplit=2)[:2]
            head = (p.parent.name, POOL + n, tag)
            table.append(head)
            if tag != "structure":
                continue
            fields = re.findall(r"^  ([\w']+) : ", block, re.M)
            suffix = [(k, "projection") for k in fields]
            suffix += [("mk", "ctor"), ("rec", "rec"), ("casesOn", "helper"),
                       ("recOn", "helper"), ("mk._flat_ctor", "helper")]
            table.extend((head[0], head[1] + "." + k, role) for k, role in suffix)
    direct = sorted((n, NS + "." + n.removeprefix(POOL)) for _, n, k in table if k in DIRECT)
    require(len(direct) == 112 and tsv(direct) == MAP.read_bytes(), "Different transition commands")
    require(len(table) == len({n for _, n, _ in table}) == 176, "Different transition records")
    return table


def predecessors():
    """Layer only changed owners. Repeating a carrier prefix can shadow an earlier method."""
    layers = prior.layers() + [dict(prior.rows(prior.MAP))]
    owners.read_history()  # Verify the earlier owner inventories.
    changes = []
    for f in ("forward-step-15c66f83", "forward-heap-0ec8184a", "forward-heap-30ccd958",
              "stage-invariant", "fwd-env-rest"):
        rows = prior.rows(prior.DOC / (f + "-names.tsv"))
        changes.append({s: t for _, s, t, *_ in rows[1:]})
    for pin in ("086d6bf5", "96c4f21a"):
        rows = prior.rows(HERE.parent / "forward-names" / (pin + ".tsv"))
        changes.append({s: t for _, s, _, _, t, *_ in rows[1:]})
    for pin in ("13afee2b", "3d458426"):
        rows = prior.rows(HERE.parent / "forward-threads" / (pin + ".tsv"))
        changes.append({s: t for _, s, t, _ in rows[1:]})
    for edition in changes:
        delta = {s: t for s, t in edition.items() if prior.lookup(s, layers) != t}
        # An unchanged child explicitly retained beneath a changed carrier wins.
        delta.update({s: t for s, t in edition.items() if prior.lookup(s, layers + [delta]) != t})
        layers.append(delta)
    return layers


def mappings(table):
    previous = predecessors()
    active = {name for _, name, _ in table}
    # FwdAt's former methods and projections keep their historical owners.
    old_fields = {n: prior.lookup(n, previous) for n in set().union(*previous)
                  if n.startswith(POOL + "FwdAt.") and n not in active}
    current = previous + [dict(prior.rows(core.MAP)), dict(prior.rows(MAP)), old_fields]
    return previous, current


def owner_table(table, current):
    rows = [(s, n, prior.lookup(n, current), tag) for s, n, tag in table]
    return tsv([("module", "source_name", "public_name", "kind"), *rows])


def git(repo, *args):
    return prior.run("git", *args, cwd=repo)


def listing(repo, pin):
    scope = ["lean/SSA.lean", "lean/SSA", "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain"]
    result = {}
    for row in git(repo, "ls-tree", "-r", pin, "--", *scope).decode().splitlines():
        obj, p = row.split("\t")
        if p.endswith(".lean") or p in scope:
            result[p] = obj.split()[2]
    require(len(result) == 1049, "Incomplete build inputs at " + pin)
    return result


def verify_build(directory, blobs):
    for p, blob in blobs.items():
        data = (directory / p.removeprefix("lean/")).read_bytes()
        require(sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == blob,
                "Different compiler input " + p)
    require(b"version 4.34.0," in prior.run("lake", "env", "lean", "--version", cwd=directory), "Wrong compiler")


def inputs(repo):
    for a, b in ((BASE, BETWEEN), (BETWEEN, PIN)):
        head = git(repo, "cat-file", "commit", b).split(b"\n\n", 1)[0].splitlines()
        require([h for h in head if h.startswith(b"parent ")] == [b"parent " + a.encode()], "Different parent")
    require(git(repo, "rev-parse", BASE + ":lean") == git(repo, "rev-parse", BETWEEN + ":lean"),
            "Intermediate Lean tree changed")
    revisions = [listing(repo, pin) for pin in (BASE, PIN)]
    root = "lean/SSA/SC.lean"
    paths = sorted(p for p in set().union(*revisions)
                   if p == root or p.startswith(("lean/SSA/SC/Thread/PoolLazyFwd", "lean/SSA/SC/Thread/PoolLazyS4")))
    rows = [(p, *(rev.get(p, "-") for rev in revisions)) for p in paths]
    changed = {p for p, a, b in rows if a != b}
    delta = git(repo, "diff", "--no-renames", "--name-only", BASE, PIN, "--", "lean/*.lean",
                "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain")
    require(len(changed) == 45 and changed == set(delta.decode().splitlines()), "Different Lean delta")

    def read(rev, p):
        return git(repo, "cat-file", "blob", rev[p]).decode()

    a, b = (read(rev, root) for rev in revisions)
    require(a.replace("import SSA.SC.Thread.PoolLazyFwdThrStopB\n", "") ==
            b.replace("import SSA.SC.Thread.PoolLazyFwdW\n", ""), "Different change to SC imports")
    texts = [{Path(p).stem: read(rev, p) for p in paths if p != root and p in rev} for rev in revisions]
    return revisions, texts, tsv([("path", "3d458426_blob", "f590ad4c_blob"), *rows])


def commands(texts, table, maps):
    def records(edition):
        out = {}
        for stem, src in edition.items():
            for n, k, ctx, mods, body in cmds(src):
                key = (stem, n)
                require(key not in out, "Duplicate command " + n)
                out[key] = (k, ctx, [v for v in mods if not v.startswith("/--")], body)
        return out

    old, new = map(records, texts)
    selected = {(s, n) for s, n, k in table if k in DIRECT}
    rows = []
    for key in sorted(old.keys() | new.keys()):
        stem, n = key
        kind = (new.get(key) or old[key])[0]
        status = ("added" if key not in old else "retired" if key not in new else
                  "edited" if old[key] != new[key] else "dependent" if key in selected else "shared")
        if kind.startswith("private "):
            public = "-"
        else:
            require((status in {"added", "edited", "dependent"}) == (key in selected), "Wrong version for " + n)
            public = prior.lookup(n, maps[0] if status == "retired" else maps[1])
        rows.append((stem, n, kind, status, public))
    counts = Counter(status for _, _, _, status, name in rows if name != "-")
    require(counts == dict(added=24, edited=64, dependent=62, shared=202, retired=30), "Different command delta")
    return tsv([("module", "source_name", "kind", "status", "public_name"), *rows])


def source(repo, dirs, table, maps, core_files, new_files):
    revisions, texts, blobs = inputs(repo)
    require(blobs == INPUTS.read_bytes(), "Different source blobs")
    require(commands(texts, table, maps) == COMMANDS.read_bytes(), "Different script inventory")
    stems = {m for m, _, _ in table} - set(core.STEMS)
    require(len(stems) == 46 and new_files == split(texts[1], stems), "Different transition split")
    require(core_files == core.split(texts[1]), "Different core split")
    for directory, revision in zip(dirs, revisions, strict=True):
        if directory:
            verify_build(directory, revision)
    print("Regenerated 105 transition modules and 20 core modules from the pinned Lean sources.")
