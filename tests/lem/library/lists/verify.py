"""Check the pinned list libraries with the common Lean linker or either native prover."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

from obligations import obligations

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "numbers"))
from replay import check_bundle, WORD_LIB
sys.path.insert(0, str(HERE.parents[1]))
from structural_native import HOL_REV, ISA_REV

COUNTS = {"list": 136, "list_extra": 17, "sorting": 15}
MODULES = "bool basic_classes function maybe tuple num assert_extra".split() + list(COUNTS)
# The digest of the concatenated binary SHA-256 digests, in declaration order.
SOURCES = "43d876f4ece354aa16c2c919f378c99ce5ecb14b4b1cf103eb5f033f4d54bb46"
GENERATED = {
    "isa": "e0f6f8360171d551a544e266e71bd75bf8e57e520c2b7ac988b0f3c532e5e096",
    "hol": "4d3d3fe3d1e34cec5c056f20c1690bb8e34bbd737719be6a941191a7e4bec8af",
}
AUXILIARY = {
    "hol": "d80603416e5e20ee178ceb1d50b7427335991424d4da257dbdc1d1331e79fb4f",
    "isa": "6f5ca875fad7be3f71b7965e0ddac18d52a6fd8e79b69bdfcc3a282e2941d6b8",
}


def auxiliary(src, dest, target, flags):
    """Extract all source lemmas and printer equations, separately from the assertions."""
    lib = src / "library"
    aux = dest / "aux"
    aux.mkdir()
    files = [f"{n}.lem" for n in COUNTS]
    labels = [label for name in files for label in
              re.findall(r"^lemma\s+(\w+)\s*:", (lib / name).read_text(), re.M)]
    if len(labels) != 54 or len(set(labels)) != len(labels):
        raise SystemExit("unexpected lemma inventory")
    subprocess.run([src / "bin/lem", *flags, "-outdir", aux, "-wl", "ign", "-auxiliary_level",
                    "all", "-only_auxiliary", *files], cwd=lib,
                   env=dict(os.environ, LEMLIB=str(lib)), check=True)
    paths = sorted(aux.iterdir())
    check_bundle(paths, AUXILIARY[target])
    return obligations(target, labels, "\n".join(p.read_text() for p in paths))


def check_printers(lib, proofs, target):
    """Separate printed equations from source inlines and the native ListLaws proofs."""
    tag = "isabelle" if target == "isa" else "hol"
    selected = [x for n in COUNTS for x in
                re.findall(rf"^declare\s+{tag}\s+target_rep\s+function\s+(\S+)",
                           (lib / (n + ".lem")).read_text(), re.M)]
    sites = set(selected)
    emitted = {k.split("_def_lemma")[0] for k in proofs if "_def_lemma" in k}
    direct = {"listEqual", "isPermutation", "sortBy"}
    if target == "isa":
        direct |= {"lookup", "delete"}
    inlines = {"null", "snoc", "reverseAppend"} if target == "isa" else {"splitAt", "partition"}
    if (len(sites) != len(selected) or sites - emitted != direct | {"cons"}
            or emitted - sites != inlines):
        raise SystemExit(f"unexpected {tag} printer or inline equation inventory")
    return (f"{len(sites)} printer sites include {len(sites & emitted)} with emitted equations,"
            f" {len(direct)} with direct laws and the built-in cons."
            f" Another {len(inlines)} equations cover source inlines.")


def generate(src, dest, target):
    lib = src / "library"
    files = [lib / (n + ".lem") for n in MODULES]
    check_bundle(files, SOURCES)
    labels = {}
    for n, count in COUNTS.items():
        text = (lib / (n + ".lem")).read_text()
        names = re.findall(r"^assert\s+(\w+)\s*:", text, re.M)
        if len(names) != count or len(set(names)) != count:
            raise SystemExit(f"unexpected assertion inventory for {n}")
        labels[n] = names
    flags = ["-isa"] if target == "isa" else ["-hol", "-hol_remove_matches"]
    subprocess.run([src / "bin/lem", *flags, "-outdir", dest, "-wl", "ign",
                    "-wl_auto_import", "err", "-wl_rename", "err", "-auxiliary_level",
                    "auto", *(f.name for f in files)], cwd=lib, env=dict(os.environ, LEMLIB=str(lib)), check=True)
    names = MODULES + [n + "Auxiliary" for n in labels]
    if target == "isa":
        paths = [dest / ("Lem_" + n + ".thy") for n in names]
        support = [src / "isabelle-lib" / n for n in ("Lem.thy", "LemExtraDefs.thy")]
    else:
        paths = [dest / ("lem_" + n + "Script.sml") for n in names]
        support = [src / "hol-lib/lemScript.sml"]
    check_bundle(paths + support, GENERATED[target])
    for path in support:
        shutil.copy(path, dest)
    return labels, auxiliary(src, dest, target, flags)


ISA_AUDIT = r"""ML_val \<open>
  val proofs = @{thms %s}
  fun closed th = null (Thm.hyps_of th) andalso null (Thm.extra_shyps th) andalso
    null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0 andalso
    null (Term.add_frees (Thm.prop_of th) []) andalso null (Term.add_vars (Thm.prop_of th) [])
  val _ = if forall closed proofs andalso null (Thm_Deps.all_oracles proofs) then ()
          else error "Open assertion or oracle"
\<close>
end
"""


def isabelle(dest, labels, proofs, archive):
    if subprocess.check_output(["isabelle", "version", "-i"], text=True).strip() != ISA_REV:
        raise SystemExit("expected Isabelle2026")
    if not archive or sha256(archive.read_bytes()).hexdigest() != WORD_LIB:
        raise SystemExit("expected the Isabelle2026 Word_Lib release")
    with tarfile.open(archive) as tf:
        tf.extractall(dest.parent, filter="data")
    for n, names in labels.items():
        f = dest / ("Lem_" + n + "Auxiliary.thy")
        body = f.read_text().rstrip()
        if re.findall(r"^lemma (\w+) *:", body, re.M) != names or not body.endswith("\nend"):
            raise SystemExit(f"unexpected Isabelle statements in {n}")
        body = body.removesuffix("end").replace("| normalization)", "| code_simp)")
        f.write_text(body + ISA_AUDIT % " ".join(names))
    laws = (HERE / "ListLaws.thy").read_text().rstrip().removesuffix("end")
    (dest / "ListLaws.thy").write_text(laws + "\n".join(proofs.values()) + ISA_AUDIT % " ".join(proofs))
    (dest / "ROOT").write_text("""session Lem_List_Assertions = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories Lem_listAuxiliary Lem_list_extraAuxiliary Lem_sortingAuxiliary ListLaws
""")
    subprocess.run(["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false",
                    "-d", dest.parent / "Word_Lib", "-D", dest], check=True)


def hol(dest, labels, proofs):
    root = Path(os.environ["HOLDIR"]).resolve()
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() != HOL_REV:
        raise SystemExit("expected the pinned HOL4 checkout")
    for n in MODULES:
        path = dest / ("lem_" + n + "Script.sml")
        path.write_text(path.read_text().replace(
            "Lib.with_flag (computeLib.auto_import_definitions, false)",
            "HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]"))
    roots = []
    for n in labels:
        name = "lem_" + n + "Auxiliary"
        path = dest / (name + "Script.sml")
        body = path.read_text().replace("open lemLib;", "")
        start = f'val _ = new_theory "{name}"'
        path.write_text(body.replace(start, start + ";\n" + (HERE / "Assertions.sml").read_text()))
        roots.append(name + "Theory.uo")
    includes = (HERE.parent / "numbers/Holmakefile").read_text().strip()
    (dest / "Holmakefile").write_text(includes + " $(HOLDIR)/src/real/analysis $(HOLDIR)/src/sort\n")
    end = "val _ = export_theory();"
    laws = (HERE / "ListLawsScript.sml").read_text().rstrip().removesuffix(end)
    (dest / "ListLawsScript.sml").write_text(laws + "\n".join(proofs.values()) + end + "\n")
    subprocess.run([root / "bin/Holmake", *roots, "ListLawsTheory.uo"], cwd=dest, check=True)
    for n, names in labels.items():
        log = (dest / ".hol/logs" / ("lem_" + n + "AuxiliaryTheory")).read_text()
        if re.findall(r"^PROVED (\w+)$", log, re.M) != names:
            raise SystemExit(f"missing or reordered HOL4 proofs in {n}")


def link(src, work):
    """Check every selected list claim and foreign site after a complete mathematical link."""
    from coverage import driver_environment

    lib = src / "library"
    check_bundle([lib / (n + ".lem") for n in MODULES], SOURCES)
    root = "+Silmaril.Logic.Lem.Library.Lists."
    deps = ("Sorting.Check.Tests", "Sorting.Literal.Defs", "Tests", "Unfoldr.Adapter")
    subprocess.run(["lake", "build", "--wfail", *(root + m for m in deps)], check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
         "--run", HERE / "Link.lean", lib, *MODULES], env=driver_environment(work),
        stdout=subprocess.PIPE, text=True)
    output = result.stdout
    if result.returncode:
        raise SystemExit(f"Lean replay failed ({result.returncode})\n{output}")
    expected = [
        "hol List 174 137 25 1", "hol List_extra 21 17 6 0", "hol Sorting 27 15 3 1",
        "isa List 174 137 29 1", "isa List_extra 21 17 5 0", "isa Sorting 27 15 5 2",
    ]
    if output.splitlines() != expected:
        raise SystemExit("unexpected linked claims or foreign sites\n" + output)
    print("target module claims closed printers theory_imports")
    print(output, end="")
    print("Both linked worlds certified both folds, four sorting functions and the refutation of insertBy_1.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem checkout (native checks also need bin/lem)")
    parser.add_argument("target", choices=("isa", "hol", "link"))
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib archive")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / args.target
        dest.mkdir()
        if args.target == "link":
            link(args.lem.resolve(), dest)
            return
        labels, proofs = generate(args.lem.resolve(), dest, args.target)
        coverage = check_printers(args.lem / "library", proofs, args.target)
        if args.target == "isa":
            isabelle(dest, labels, proofs, args.word_lib)
        else:
            hol(dest, labels, proofs)
        print(f"{args.target} proved {sum(COUNTS.values())} closed assertions.")
        print(coverage)
        for label, names in (("Source lemmas", [k for k in proofs if k.startswith("src_")]),
                             ("Emitted equations (including inlines and ordered versions)", [k for k in proofs if "_def_lemma" in k])):
            refuted = [k for k in names if k.endswith("_false")]
            guarded = [k for k in names if k.endswith(("_ordered", "_on_domain"))]
            print(f"{label}: {len(names) - len(refuted) - len(guarded)} unconditional,"
                  f" {len(guarded)} conditional, {len(refuted)} refuted.")
            for name in refuted + guarded:
                print("  " + name)


if __name__ == "__main__":
    main()
