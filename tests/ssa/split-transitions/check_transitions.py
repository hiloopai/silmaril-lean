"""Check the split S3 headers, named clients, owners and kernel proofs. All inputs are local."""

import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import compare
import operators
from inventory import (API, COMMANDS, HERE, IMPL, INPUTS, MAP, OWNERS, core, entries,
                       library, mappings, owner_table, prior, require, source, tsv)

EARLIER = ["Silmaril.SSA.Krishnaswami" + k + ".Thms" for k in (
    "Current", "FreeShown", "ForwardStep", "ForwardHeap", "StageInvariant",
    "FwdEnvRest", "ForwardNames", "ForwardThreads", "SplitS3")]
IMPORTS = [*EARLIER, API + ".Thms"]
ORDERS = [IMPORTS, IMPORTS[::-1]]
FIXTURES = core.FIXTURES + [HERE.parent / "forward-step/Return.lean"]
CLIENTS = [*core.CLIENTS,
           *(HERE.parent / "forward-threads" / (k + ".lean") for k in (
               "Thread", "PrivateSlots", "Boundary", "Occupied")),
           *(HERE / (k + ".lean") for k in ("Clients", "Return", "Macro"))]
SCRIPTS = "4463f3cf9031f6c3f049d22249b301404bcf98114890e1b07b2541d936c6e1da"
DIGESTS = {
    INPUTS: "b1c434b68a1f4571f9a79be80d0af2e1713ea203c8877b6c1ee1195d092f73df",
    MAP: "330cd693d77c7bec18b1ec573be79310cdcda8779a697deda2b2aa73dfa3ad7f",
    OWNERS: "d1342760733cb4086815c060e8eb7e3e408a920397ee6b63e225fc87f512a1bb",
    COMMANDS: "d6c22e08d2a12a0f8bc5364836ee917510a33bd2841b2d0e4fb3ee47c09e7410",
}


def prepare(tmp):
    for f, expected in DIGESTS.items():
        require(prior.digest(f.read_bytes()) == expected, "Changed " + f.name)
    old, digest = library(core.API, core.BODIES)
    require(digest == core.LIBRARY, "Different core")
    new, digest = library(API, IMPL)
    require(digest == SCRIPTS and len(new) == 105, "Different transition library")
    table = sorted(core.inventory(old) + entries(new))
    maps = mappings(table)
    require(owner_table(table, maps[1]) == OWNERS.read_bytes(), "Different owner inventory")
    for label, layers in zip(("previous", "current"), maps, strict=True):
        operators.write_map(tmp / label, layers)
    (tmp / "Audit.lean").write_text(compare.audit())
    (tmp / "table").write_bytes(tsv(table))
    (tmp / "keys").write_bytes(tsv((n,) for _, n, kind in table if kind == "theorem"))
    (tmp / "owners").write_bytes(tsv(
        ((core.API if m in core.STEMS else API).split(".")[-1], m, p, k)
        for m, _, p, k in prior.rows(OWNERS)[1:]))
    return table, maps, old, new


def name_checks(maps):
    names = {p for _, _, p, _ in prior.rows(OWNERS)[1:]}
    for _, n, _, status, p in prior.rows(COMMANDS)[1:]:
        if p == "-":
            continue
        require(p == prior.lookup(n, maps[1]), "Wrong current or retained owner of " + n)
        names.add(p)
        if status != "added":
            names.add(prior.lookup(n, maps[0]))
    return "".join("#check @" + n + "\n" for n in sorted(names))


def clients(tmp, checks):
    for file in FIXTURES + CLIENTS:
        src = file.resolve().relative_to(Path.cwd())
        out = tmp / src.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        core.lean(tmp, "-o", out, src, root=".")
    guide = (prior.DOC / "krishnaswami-split-transitions.md").read_text()
    blocks = re.findall(r"^```lean\n(.*?)^```$", guide, flags=re.M | re.S)
    require(len(blocks) == 1, "Missing guide example")
    (tmp / "Guide.lean").write_text(blocks[0])
    core.lean(tmp, tmp / "Guide.lean")
    for order in ORDERS:
        imports = "module\n" + "".join("import " + m + "\n" for m in order)
        for file in CLIENTS:
            text = imports + file.read_text().removeprefix("module\n")
            if file == HERE / "Clients.lean":
                text += "\n" + checks
            (tmp / "Order.lean").write_text(text)
            core.lean(tmp, tmp / "Order.lean")
    print("Checked the guide and all 11 clients in both orders.")
    print(core.lean(tmp, "--run", HERE / "Replay.lean", tmp / "owners", *IMPORTS, root=HERE).decode(), end="")


def check(opts, tmp):
    table, maps, old, new = prepare(tmp)
    checks = name_checks(maps)
    reference = None
    if opts.repo:
        dirs = (opts.previous_lean_dir, opts.lean_dir or opts.repo / "lean")
        source(opts.repo, dirs, table, maps, old, new)
        reference = compare.compare(tmp, ["SSA"], dirs[1])
        for i, d in enumerate(dirs):
            if d:
                operators.constructors(tmp, d, ["SSA"])
                compare.original_clients(tmp, d, i == 1)
        compare.cumulative(tmp, ORDERS, dirs)
    for order in ORDERS:
        operators.constructors(tmp, ".", order)
        streams = compare.compare(tmp, order)
        if reference is not None:
            require(streams == reference, "Raw and paired snapshots differ across compilers or orders")
        reference = streams
    clients(tmp, checks)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", nargs="?", type=Path, help="local SSA Git store")
    parser.add_argument("--lean-dir", type=Path, help="built f590ad4c Lean project (default REPO/lean)")
    parser.add_argument("--previous-lean-dir", type=Path, help="also verify the 3d458426 Lean project")
    args = parser.parse_args()
    if (args.lean_dir or args.previous_lean_dir) and not args.repo:
        parser.error("source builds require the local Git store")
    with TemporaryDirectory() as tmp:
        check(args, Path(tmp))
