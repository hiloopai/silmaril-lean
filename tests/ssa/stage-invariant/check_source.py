"""Compare Neel Krishnaswami's two S4 modules with the public headers at cf4d4394."""

import argparse
from importlib import import_module
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

import stage
from size_of import compare

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "forward-step"))
stepcheck = import_module("forward-step.check_source")
chain = stepcheck.guard.prior
digest = chain.digest
driver = Path(__file__).resolve().with_name("Audit.lean")
step = stepcheck.step
PINS = {
    stage.DOC / "forward-step-15c66f83-names.tsv": "6e6608a38f14a139e3bda1ec97797d886430fe8274b0986cc87e36285a397217",
    stage.DOC / "forward-heap-0ec8184a-names.tsv": "742ae280bb174dbed46c439f2b415641c26835e2f5718fba8831d7c19f453490",
    stage.DOC / "forward-heap-30ccd958-names.tsv": "3489b986796feca8368f813dc517da4332d937e6d1bfb7103e06ac792def3c2f",
}
DELTA = stage.DOC / "delta-stage-invariant.tsv"
TABLE = stage.DOC / "stage-invariant-names.tsv"
HASHES = {
    **{p: stepcheck.HASHES[p] for p in step.HISTORY},
    **PINS,
    TABLE: "dbc4e591752751d1c607eb6bc38f91220fae1259d49af68c5ddcd6a29cb984fa",
    DELTA: "e41de8a9dd55347a0d4affcd03f23f8ec9e60bc92ec700acc612c38d48ff748c",
}
SCRIPTS = "6424f0c56349e2ba967fb34fa93668b7aa4140ded01c9b91f421d882940552ec"
SOURCE = "6913199253e6ffc784c9b066a78fa7d00d977ffd01e49e69d5fe348bb7015a8c"
PORT = "6932d1830dba6d3e9f19055e89c2f1c5cc9ec5b67e1a4fb321d196c154a09e2b"


def export(directory, mode):
    with TemporaryDirectory() as tmp:
        free = Path(tmp) / "shown.tsv"
        free.write_bytes(step.table(list(step.prior_rows(step.SHOWN))))
        history = [free if path == step.SHOWN else path for path in step.HISTORY]
        return chain.prior.export(directory, mode, TABLE, driver=driver, history=[*history, *PINS])


def lean_blob(repo):
    """Verify the same pins and Lean paths without reading the upstream notes."""
    def git(*args):
        return chain.run("git", "--no-replace-objects", "-C", repo, *args)

    def blob(rev, path):
        return git("cat-file", "blob", f"{rev}:{path}")

    expected = {}
    for line in DELTA.read_text().splitlines()[1:]:
        path, *hashes = line.split("\t")
        if path.endswith(".lean"):
            expected[path] = hashes
    changed = set()
    for a, b in zip(stage.PINS, stage.PINS[1:]):
        if git("show", "-s", "--format=%P", b).decode().strip() != a:
            raise ValueError(f"Unexpected parent of {b}")
        paths = git("diff", "--no-renames", "--name-only", a, b, "--", "lean/*.lean",
                    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json")
        changed.update(paths.decode().splitlines())
    if changed != expected.keys():
        raise ValueError("Different Lean paths")
    for path, hashes in expected.items():
        for rev, h in zip(stage.PINS, hashes, strict=True):
            actual = digest(blob(rev, path)) if git("ls-tree", rev, "--", path) else "-"
            if actual != h:
                raise ValueError(f"Different {rev[:8]} input: {path}")
    return blob


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store")
    parser.add_argument("build", nargs="?", type=Path, help="built cf4d4394 Lean project")
    parser.add_argument("--lean-only", action="store_true", help="skip original Markdown blobs")
    parser.add_argument("--output", type=Path, help="save verified regenerated files in a new directory")
    opts = parser.parse_args()
    if bool(opts.repo) != bool(opts.build) or ((opts.output or opts.lean_only) and not opts.repo):
        parser.error("Direct comparison requires both a Git store and a built project")
    for path, expected in HASHES.items():
        if digest(path.read_bytes()) != expected:
            raise ValueError(f"Different table: {path}")
    roots = [Path(p.replace(".", "/")) / "Thread" for p in (stage.ROOT, stage.PROOFS)]
    files = {p: p.read_bytes() for tree in roots for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != SCRIPTS:
        raise ValueError("Different split modules")

    port = export(".", "port")
    if digest(port) != PORT or port != export(".", "reverse"):
        raise ValueError("Different declarations or order-dependent import")
    print("Checked 81 source records, 24 dependencies and 8 earlier helpers in both orders.")
    if opts.repo:
        blob = lean_blob(opts.repo) if opts.lean_only else chain.checked_blob(opts.repo, stage.PINS, DELTA)
        inputs = {key: blob(stage.PIN, stage.path(key)).decode() for key in stage.STEMS}
        regenerated, names = stage.split(inputs)
        if regenerated != files or names != TABLE.read_bytes():
            raise ValueError("Different scripts or owner table")
        chain.prior.prior.check_build(opts.build, blob, stage.PIN, stage.STEMS)
        source = export(opts.build, "source")
        if digest(source) != SOURCE:
            raise ValueError("Different source compiler export")
        compare(source, port)
        print("Regenerated six modules and the owner table. The exports agree modulo OLRd size generation.")
        if opts.output:
            opts.output.mkdir(parents=True, exist_ok=False)
            for path, data in {**regenerated, TABLE: names}.items():
                target = opts.output / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)


if __name__ == "__main__":
    main()
