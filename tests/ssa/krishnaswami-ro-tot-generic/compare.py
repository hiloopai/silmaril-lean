"""Compare Neel Krishnaswami's concurrent calculus under the two native toolchains."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {"029ee33c7f2a022ced9aab709519aa7b191b8c63", "8f0221eb387cd6d8c28889dfcb8d7a257952d98c"}
GROUP = "SSA.Generic.Calculus.Conc"
API = "Silmaril.SSA.KrishnaswamiRoTot.Generic"
TARGETS = [API + ".Thms", "Silmaril.SSA.KrishnaswamiLift.Generic.Thms", "Silmaril.SSA.KrishnaswamiStep2.Thms"]
DRIVER = "3e16ea5e76499b0519e39a6fef81d44e5065c4f742e1e15e2044dce37eff75d3"
BASE_MAP = "d46a984614caf0b3c6ff0860d1c295713ca66530b788322cf4f3ff69c998a48b"
LOCATIONS = "54b55732582a09a04e0eb39182504078e682d4aaeb1d10fadb30ad4fb854e65f"
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Wrong SHA-256 for {path}")
    return data.decode()


def prepare(source, audit, tmp):
    pin = check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
    if pin not in PINS or check_output(["git", "status", "--porcelain", "--", "lean"], cwd=source):
        raise ValueError("Expected a clean author checkout at one of the two pins")
    roots = [f"{GROUP}.{p.stem}" for p in sorted((source / "lean/SSA/Generic/Calculus/Conc").glob("*.lean"))]
    if len(roots) != 59:
        raise ValueError("Incomplete concurrent calculus")
    with (HERE / "source.tsv").open() as f:
        inventory = list(csv.DictReader(f, delimiter="\t"))
    if len(inventory) != 30 or sum(r["change"] == "direct" for r in inventory) != 19:
        raise ValueError("Incomplete file inventory")
    headers = {}
    for row in inventory:
        checked(source / row["source_path"], row["sha256_at_" + pin[:8]])
        headers[GROUP + "." + Path(row["source_path"]).stem] = row["public_header"]

    # Adapt only the source roots, rule count and expected totals. Keep the
    # cumulative driver's closure, visibility, kernel checks and strict mode.
    driver = checked(audit / "Declarations.lean", DRIVER)
    modules = ", ".join("`" + name for name in roots)
    driver = driver.replace("importModules #[{module := `SSA}]",
                            "importModules (#[" + modules + "].map fun n => {module := n})")
    driver = driver.replace("unless m.module.getRoot == `SSA do continue",
                            "unless (`" + GROUP + ").isPrefixOf m.module do continue", 1)
    driver = driver.replace("d.ctors.length == 112", "d.ctors.length == 113")
    driver = driver.replace("(911, 20911, 20919)", "(107, 2821, 2821)")
    (tmp / "Declarations.lean").write_text(driver)

    mapping = dict(row.split("\t") for row in checked(audit / "names.tsv", BASE_MAP).splitlines())
    mapping["«commandDerive_rule_set_As_,_At_With_»"] = "SSA.Va743ddf4.Ref.ruleSetSyntax"
    mapping["SSA.Ref.ruleFlag"] = "SSA.Va743ddf4.Ref.ruleFlag"
    added = dict(row.split("\t") for row in (HERE / "names.tsv").read_text().splitlines())
    mapping.update(added)
    (tmp / "map.tsv").write_text("".join(f"{k}\t{v}\n" for k, v in mapping.items()))
    return roots, headers, added


def compile_driver(cwd, tmp, side):
    c = tmp / (side + ".c")
    run(["lake", "env", "lean", *FLAGS, "-R", tmp, "-c", c, tmp / "Declarations.lean"], cwd=cwd, check=True)
    run(["lake", "env", "leanc", "-O2", "-o", tmp / side, c], cwd=cwd, check=True)


def compare(source, audit, tmp):
    roots, headers, added = prepare(source, audit, tmp)
    binders = {}
    for side, cwd, modules in [("source", source / "lean", roots), ("target", ROOT, TARGETS)]:
        binders[side] = check_output(["lake", "env", "lean", *FLAGS, "--run", HERE / "Binders.lean",
                                      side, HERE / "names.tsv", *modules], cwd=cwd)
        compile_driver(cwd, tmp, side)
    if binders["source"] != binders["target"]:
        raise ValueError("Different named arguments")

    data = tmp / "source.jsonl"
    with data.open("w") as f:
        run(["lake", "env", tmp / "source", "export"], stdout=f, cwd=source / "lean", check=True)
    report = check_output(["lake", "env", tmp / "target", "verify", data, tmp / "map.tsv", *TARGETS],
                          cwd=ROOT, text=True)
    locations, mapped, files = [], {}, set()
    for row in report.splitlines():
        mod, line, name, owner, dest, sig, val = row.split("\t")
        if sig not in {"same", "defeq"} or val not in {"same", "defeq", "-", "recursor"}:
            raise ValueError(f"Unexpected comparison for {name}")
        kind = val if val in {"-", "recursor"} else "definition"
        locations.append(f"{mod}\t{line}\t{name}\t{kind}\n")
        if dest.startswith("SSA.V029ee33c."):
            if sig != "same" or headers[mod] != owner.rsplit(".", 1)[0] + ".Thms":
                raise ValueError(f"Unexpected signature or header for {name}")
            mapped[name] = dest
            files.add(mod)
    if mapped != added or len(mapped) != 881 or files != headers.keys():
        raise ValueError("Incomplete versioned name or file inventory")
    if sha256("".join(sorted(locations)).encode()).hexdigest() != LOCATIONS:
        raise ValueError("Unexpected source locations or value kinds")
    print(f"Matched {len(locations)} declarations, including {len(mapped)} new names and their arguments.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="built ssa-v2 checkout")
    parser.add_argument("audit", type=Path, help="directory containing the pinned public cumulative audit")
    args = parser.parse_args()
    with TemporaryDirectory() as out:
        compare(args.source.resolve(), args.audit.resolve(), Path(out))
