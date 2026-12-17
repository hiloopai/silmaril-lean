"""Compare Neel Krishnaswami's c89fc0e2 increment using both Lean toolchains."""

import argparse
import csv
import json
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
DOCS = ROOT / "docs/ssa/ssa-v2"
PIN = "c89fc0e23c4af994033f7f6d3bb2d546cc6bde33"
SOURCE = "SSA.SC.Std.SoundUnifFalse"
PORT = "Silmaril.SSA.KrishnaswamiUnifFalse.Thms"
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
DRIVER = "3e16ea5e76499b0519e39a6fef81d44e5065c4f742e1e15e2044dce37eff75d3"
BASE_MAP = "d46a984614caf0b3c6ff0860d1c295713ca66530b788322cf4f3ff69c998a48b"


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Different SHA-256 for {path}")
    return data.decode()


def table(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def name_map(audit, rows):
    entries = checked(audit / "names.tsv", BASE_MAP).splitlines()
    mapping = dict(line.split("\t") for line in entries)
    for r in table(DOCS / "sound-in-names.tsv"):
        mapping[r["source_name"]] = r["kernel_name"]
    for r in table(DOCS / "started-total-names.tsv"):
        mapping[r["source_name"]] = r["public_name"]
    for topic in ("started-sc", "ro-tot-generic"):
        with (ROOT / "tests/ssa" / ("krishnaswami-" + topic) / "names.tsv").open() as f:
            mapping.update(csv.reader(f, delimiter="\t"))
    for suffix in ("Ref.SafeRel.RoInvTotAtR", "Ref.scTotCl_roInvTotAtR", "SC.Std.CEq.sound_std_teq"):
        mapping["SSA." + suffix] = "SSA.V029ee33c." + suffix
    # Use the original poolR implementation in this import closure.
    mapping["SSA.SC.EqSem.pool"] = "SSA.Designated.SC.EqSem.poolR"
    mapping["SSA.Ref.CEqJ.holds_pool_of_teq"] = "SSA.Designated.Ref.CEqJ.holds_poolR_of_teq"
    for suffix in "bind dagger forget fork frame refl safe symm trans".split():
        mapping["SSA.SC.PoolRel." + suffix] = "SSA.Designated.SC.PoolRelR." + suffix
    mapping.update((r["source"], r["kernel"]) for r in rows)
    return mapping


# Use the cumulative exporter's expression encoding for proof terms too.
# This pass does not unfold constants or use Lean's proof irrelevance.
BODIES = """
private def arguments : Expr → List String
  | .forallE n _ b _ => n.eraseMacroScopes.toString :: arguments b
  | .mdata _ b => arguments b
  | _ => []

private def bodies (env : Environment) (file : String) : Write Unit := do
  for line in ← IO.FS.lines file do
    let [name, proof] := line.splitOn "\\t" | throw <| IO.userError "Expected two columns"
    let some (.thmInfo c) := env.find? proof.toName | throw <| IO.userError s!"Missing {proof}"
    let ty ← encode c.type
    let val ← encode c.value
    IO.println (toJson (name, arguments c.type, ty, val)).compress
"""


def driver(audit, rows):
    code = checked(audit / "Declarations.lean", DRIVER)
    roots = ", ".join("`" + r["source"] for r in rows)
    modules = ", ".join("`" + m for m in sorted({r["module"] for r in rows}))
    code = code.replace("unless m.module.getRoot == `SSA do continue",
                        f"unless [{modules}].contains m.module do continue", 1)
    code = code.replace("let some line := lines.find? c.name",
                        f"unless [{roots}].contains c.name do continue\n      let some line := lines.find? c.name")
    return code.split("public def main")[0] + BODIES + """
public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let load := fun (m : String) => importModules #[{module := m.toName}] {} (level := .private)
  match args with
  | ["terms", m, file] => (bodies (← load m) file).run' {}
  | ["export", m] => (writeAll (← load m) true).run' {}
  | ["verify", data, names, m] => verify true data names [m] (116, 1656, 1656)
  | _ => throw <| IO.userError "Invalid arguments"
"""


def rename(mapping, name):
    if name in mapping or "." not in name:
        return mapping.get(name, name)
    parent, leaf = name.rsplit(".", 1)
    return rename(mapping, parent) + "." + leaf


def terms(path, mapping, intern):
    # Re-intern both DAGs in a shared dictionary. Compare the complete node
    # keys, independent of the original sharing and serialization order.
    edges = {"pi": ["domain", "body"], "lam": ["domain", "body"], "app": ["f", "x"],
             "proj": ["arg"], "letE": ["domain", "value", "body"]}
    ids, result = [], {}
    with path.open() as f:
        for line in f:
            row = json.loads(line)
            if isinstance(row, list):
                name, (args, (ty, body)) = row
                result[name] = (args, ids[ty], ids[body])
                continue
            kind, node = next(iter(row["node"]["expr"].items()))
            if kind in ("const", "proj"):
                node["n"] = rename(mapping, node["n"])
            for key in edges.get(kind, []):
                node[key] = ids[node[key]]
            key = json.dumps((kind, node), sort_keys=True, separators=(",", ":"))
            ids.append(intern.setdefault(key, len(intern)))
    return result


def compare(source, audit, tmp):
    if (check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip() != PIN
            or check_output(["git", "status", "--porcelain", "--", "lean"], cwd=source)):
        raise ValueError("Expected a clean author checkout at " + PIN)
    files = table(DOCS / "delta-unif-false.tsv")
    changes = check_output(["git", "diff", "--name-only", PIN + "^", PIN], cwd=source, text=True)
    if changes.splitlines() != [r["path"] for r in files]:
        raise ValueError("Different changed files")
    for row in files:
        checked(source / row["path"], row["sha256_c89fc0e2"])
        for rev, key in [(PIN + "^", "blob_97280511"), (PIN, "blob_c89fc0e2")]:
            blob = check_output(["git", "ls-tree", rev, row["path"]], cwd=source, text=True)
            if (blob.split()[2] if blob else "-") != row[key]:
                raise ValueError(f"Different Git blob for {row['path']} in {rev}")

    rows = table(DOCS / "unif-false-names.tsv")
    mapping = name_map(audit, rows)
    (tmp / "map").write_text("".join(f"{k}\t{v}\n" for k, v in mapping.items()))
    (tmp / "Compare.lean").write_text(driver(audit, rows))
    for side, cwd, root in [("native", source / "lean", SOURCE), ("port", ROOT, PORT)]:
        c = tmp / (side + ".c")
        run(["lake", "env", "lean", *FLAGS, "-R", tmp, "-c", c, tmp / "Compare.lean"], cwd=cwd, check=True)
        run(["lake", "env", "leanc", "-O2", "-o", tmp / side, c], cwd=cwd, check=True)
        with (tmp / "proofs").open("w") as f:
            for r in rows:
                dest = r["implementation"] if r["implementation"] != "-" else r["kernel"]
                print(r["source"], r["source"] if side == "native" else dest, sep="\t", file=f)
        with (tmp / (side + ".jsonl")).open("w") as f:
            run(["lake", "env", tmp / side, "terms", root, tmp / "proofs"], cwd=cwd, stdout=f, check=True)

    intern = {}
    split = {r["implementation"]: r["kernel"] for r in rows if r["implementation"] != "-"}
    native = terms(tmp / "native.jsonl", mapping, intern)
    port = terms(tmp / "port.jsonl", split, intern)
    if len(native) != 9 or port != native:
        raise ValueError("Different named arguments, types or proof terms: " +
                         str([k for k, v in native.items() if port.get(k) != v]))
    # The digest records the whole comparison. Equality above is independent
    # of hashing, including the check of each binder's implicitness.
    digest = sha256(json.dumps([list(intern), native], separators=(",", ":")).encode()).hexdigest()
    print(f"All nine signatures and proof terms agree structurally (SHA-256 {digest}).")

    with (tmp / "closure").open("w") as f:
        run(["lake", "env", tmp / "native", "export", SOURCE], cwd=source / "lean", stdout=f, check=True)
    report = check_output(["lake", "env", tmp / "port", "verify", tmp / "closure", tmp / "map", PORT],
                          cwd=ROOT, text=True)
    results = [line.split("\t") for line in report.splitlines()]
    expected = {tuple(r[k] for k in ("module", "line", "source", "header", "kernel")) for r in rows}
    if {tuple(r[:5]) for r in results if r[1] != "0" and r[5] == "same"} != expected:
        raise ValueError("Different source locations, owners or public types")
    print(f"Checked {len(results)} declarations, "
          f"{sum(r[-1] in ('same', 'defeq') for r in results)} definition values and "
          f"{sum(r[-1] == 'recursor' for r in results)} recursors.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="built ssa-v2 checkout at c89fc0e2")
    parser.add_argument("audit", type=Path, help="Silmaril cumulative check at 33de82b8")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        compare(args.source.resolve(), args.audit.resolve(), Path(d))
