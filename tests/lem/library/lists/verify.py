"""Check the original list library assertions and laws in the two native provers."""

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


# Methods for all four universally quantified source lemmas in List_extra.
EXTRA = {
    "head_tail_cons": ("Cases >> simp []", "by auto"),
    "init_last_append": ("Cases >> simp [listTheory.APPEND_FRONT_LAST]", "by simp"),
    "init_last_dest": ("Cases >> simp [dest_init_def, dest]",
                       "by (intro allI, rename_tac l, case_tac l) (simp_all add: dest)"),
    "nth_index": ("simp [index]", "by simp"),
}
EXTRA_DIGEST = {
    "hol": "fdeeeeec67e7bbf6509bd70930d6f0f5ceee3f9b21f706923b9b8fedc38a84e9",
    "isa": "9b2c15ad606a5c1f1ff5225aeea8db57c665de7146498ad8ba2a9ca8ed608e4b",
}


def extra_claims(src, dest, target, flags):
    """Take only the named source terms from the all-lemmas auxiliary output."""
    lib = src / "library"
    text = (lib / "list_extra.lem").read_text()
    if re.findall(r"^lemma\s+(\w+)\s*:", text, re.M) != list(EXTRA):
        raise SystemExit("unexpected List_extra lemmas")
    aux = dest / "extra"
    aux.mkdir()
    subprocess.run([src / "bin/lem", *flags, "-outdir", aux, "-wl", "ign", "-auxiliary_level",
                    "all", "-only_auxiliary", "list_extra.lem"], cwd=lib,
                   env=dict(os.environ, LEMLIB=str(lib)), check=True)
    path = aux / ("Lem_list_extraAuxiliary.thy" if target == "isa" else "lem_list_extraAuxiliaryScript.sml")
    if sha256(path.read_bytes()).hexdigest() != EXTRA_DIGEST[target]:
        raise SystemExit("unexpected List_extra auxiliary output")
    body = path.read_text()
    proofs = []
    for name, (tac, method) in EXTRA.items():
        if target == "isa":
            term, = re.findall(rf'^lemma {name}:\n("[^"]*")$', body, re.M)
            proofs.append(f"lemma {name}:\n{term}\n{method}\n")
        else:
            term, = re.findall(rf'^val {name} = store_thm\("{name}",\n(``[^`]*``),', body, re.M)
            proofs.append(f'val _ = checked "{name}" (prove ({term}, {tac}));')
    return "\n".join(proofs) + "\n"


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
    return labels, extra_claims(src, dest, target, flags)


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


def isabelle(dest, labels, extra, archive):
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
    (dest / "ListLaws.thy").write_text(laws + extra + ISA_AUDIT % " ".join(EXTRA))
    (dest / "ROOT").write_text("""session Lem_List_Assertions = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories Lem_listAuxiliary Lem_list_extraAuxiliary Lem_sortingAuxiliary ListLaws
""")
    subprocess.run(["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false",
                    "-d", dest.parent / "Word_Lib", "-D", dest], check=True)


def hol(dest, labels, extra):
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
    (dest / "ListLawsScript.sml").write_text(laws + extra + end + "\n")
    subprocess.run([root / "bin/Holmake", *roots, "ListLawsTheory.uo"], cwd=dest, check=True)
    for n, names in labels.items():
        log = (dest / ".hol/logs" / ("lem_" + n + "AuxiliaryTheory")).read_text()
        if re.findall(r"^PROVED (\w+)$", log, re.M) != names:
            raise SystemExit(f"missing or reordered HOL4 proofs in {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem checkout with bin/lem built")
    parser.add_argument("target", choices=("isa", "hol"))
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib archive")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / args.target
        dest.mkdir()
        labels, extra = generate(args.lem.resolve(), dest, args.target)
        if args.target == "isa":
            isabelle(dest, labels, extra, args.word_lib)
        else:
            hol(dest, labels, extra)
        print(f"{args.target} proved {sum(COUNTS.values())} closed assertions, {len(EXTRA)} List_extra lemmas and the list laws.")


if __name__ == "__main__":
    main()
