"""Check Neel Krishnaswami's SC forward revisions, optionally against local builds."""

import argparse
from importlib import import_module
from pathlib import Path

import chain

prior = import_module("forward-s4.check_source")
digest, run = prior.digest, prior.run

AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = chain.DOC / "delta-forward-chain.tsv"
TABLES = {pin: chain.DOC / f"forward-chain-{pin[:8]}-names.tsv" for pin in chain.GROUP}
HASHES = {
    **{p: prior.HASHES[p] for p in chain.HISTORY[:-1]},
    chain.HISTORY[-1]: "daa70a06f05df65dbf1a6d0fa3e005fa1f7ec6a2417926266d50aad216f292df",
    TABLES[chain.CHAIN]: "bab5ed21396c37764276cb027ba6e3ef4cb49b1b8d01cbc9837770de92614cea",
    TABLES[chain.SUPPORT]: "e56b601d2692435e7426305a57cba4bb592df0714a9061826d7f0381d7af96da",
    TABLES[chain.PHASE]: "14e58624b9fc5376977f795f96ab74e757c4630e36fbdf1f9030734edb51cb0a",
    DELTA: "e6c96159184c9cbb49294df3d124a3fdf06e1d0a864ac7bb8d9e71b793eb82b8",
}
SCRIPTS = "dc6c91904f661493c82d2c0fcb7a59defe98e35f6fc596215ac6b61c4502bc90"
EXPORTS = {
    chain.CHAIN: "4f1d474d9355200af11d78d33f719c4192b37db5db4010f6f2968a856f418419",
    chain.SUPPORT: "f36a842783aa0fa87fe16668cd568c35d0a1ab056513df0db1e25ba435260914",
    chain.PHASE: "05770991161aa3f7bbe8526b66925af9e3ccd5fee90cb05b321c6dac25d0fdf7",
}


def checked_blob(repo, pins, delta):
    """Require the exact linear parent chain and every changed Lean or concurrent path."""
    def git(*args):
        return run("git", "--no-replace-objects", "-C", repo, *args)

    def blob(rev, p):
        return git("cat-file", "blob", f"{rev}:{p}")

    paths = set()
    for before, after in zip(pins, pins[1:]):
        commit = git("cat-file", "commit", after).split(b"\n\n", 1)[0].splitlines()
        if [s for s in commit if s.startswith(b"parent ")] != [b"parent " + before.encode()]:
            raise ValueError(f"Unexpected parent of {after}")
        paths.update(git("diff", "--no-renames", "--name-only", before, after, "--",
                         "lean/", "notes/concurrent/").decode().splitlines())
    rows = ["source_path\t" + "\t".join("sha256_at_" + r[:8] for r in pins)]
    for p in sorted(paths):
        hs = [digest(blob(r, p)) if git("ls-tree", r, "--", p) else "-" for r in pins]
        rows.append("\t".join([p, *hs]))
    if delta.read_bytes() != ("\n".join(rows) + "\n").encode():
        raise ValueError("Wrong Git delta")
    return blob


def check_release(adapter, driver, tables, hashes, scripts, exports, delta, stems):
    """Check every edition with its own compiler before saving any regenerated files."""
    parser = argparse.ArgumentParser(description=adapter.__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local Git store")
    parser.add_argument("builds", nargs="*", type=Path,
                        help="built Lean project directories in pin order: " +
                        ", ".join(p[:8] for p in tables))
    parser.add_argument("--output", type=Path, help="save verified regeneration in a new directory")
    opts = parser.parse_args()
    if (opts.repo and len(opts.builds) != len(tables)) or (opts.output and not opts.repo):
        parser.error("Direct comparison requires a Git store and one build per Lean pin")
    for p, expected in hashes.items():
        if digest(p.read_bytes()) != expected:
            raise ValueError(f"Different table: {p}")
    paths = [Path(m.replace(".", "/")) / area for m in (adapter.ROOT, adapter.PROOFS)
             for area in adapter.GROUP.values()]
    files = {p: p.read_bytes() for tree in paths for p in tree.rglob("*.lean")}
    lines = "".join(f"{p.as_posix()}\t{digest(files[p])}\n" for p in sorted(files))
    if digest(lines.encode()) != scripts:
        raise ValueError("Different split modules")
    if opts.repo:
        blob = checked_blob(opts.repo, adapter.PINS, delta)
        builds = dict(zip(tables, opts.builds))
        previous = {s: blob(adapter.BASE, chain.path(s)).decode() for s in stems[adapter.BASE]}
        regenerated = {}
        names = {}
    for pin, table in tables.items():
        def export(directory, mode):
            return prior.export(directory, mode, table, driver=driver, history=adapter.HISTORY)

        compiled = export(".", "port")
        if digest(compiled) != exports[pin] or export(".", "reverse") != compiled:
            raise ValueError(f"Different declarations or order-dependent import at {pin}")
        print(f"{pin[:8]} passed in both orders ({len(compiled.splitlines())} records).")
        if opts.repo:
            inputs = {s: blob(pin, chain.path(s)).decode() for s in stems[pin]}
            part, names[table] = adapter.split(inputs, previous, pin)
            if regenerated.keys() & part.keys() or names[table] != table.read_bytes():
                raise ValueError(f"Overlapping owners or different table at {pin}")
            regenerated.update(part)
            prior.prior.check_build(builds[pin], blob, pin, stems[pin])
            if export(builds[pin], "source") != compiled:
                raise ValueError(f"Different compiler exports at {pin}")
            previous = inputs
    if opts.repo:
        if files != regenerated:
            raise ValueError("Different split modules")
        print(f"Regenerated {len(files)} modules and {len(names)} tables. All compiler exports match.")
        if opts.output:
            opts.output.mkdir(parents=True, exist_ok=False)
            for p, data in {**regenerated, **names}.items():
                target = opts.output / p
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)


if __name__ == "__main__":
    stems = {chain.BASE: chain.STEMS[:3], **dict.fromkeys(TABLES, chain.STEMS)}
    check_release(chain, AUDIT, TABLES, HASHES, SCRIPTS, EXPORTS, DELTA, stems)
