"""Check typed Lem word bindings in Lean or prove their printed claims in Isabelle or HOL4."""

import argparse
from hashlib import sha256
import json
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

MODULES = "bool basic_classes function maybe num tuple list string show word machine_word".split()
# SHA-256 of the concatenated binary SHA-256 digests, before porting proof methods.
SOURCES = "a152d7c141d4f37c7bae7900b161d11595200bf9dc7ebb98f1e359431ec0222c"
GENERATED = {
    "isa": "56912b3c1395383b87547d3eedf13df0c288aa7613deaef30eca76326f548665",
    "hol": "3cce1bae678564e2355b4c9e44fe540207b3a1150539e9f33881dee4cb018db4",
}
LEMMAS = {
    "boolListFrombitSeq_len": "bits_length",
    "bitSeqFromBoolList_nothing": "constructor_empty",
    "boolListFromInteger_inverse_1": "signed_roundtrip",
    "boolListFromInteger_inverse_2": "list_roundtrip trimmed_def drop_while",
    "integerFromBitSeq_inv": "unbounded",
}


def generate(src, target, dest):
    lib = src / "library"
    files = [lib / (n + ".lem") for n in MODULES]
    check_bundle(files, SOURCES)
    labels = {}
    selector = "isabelle" if target == "isa" else "hol"
    for n, count in [("word", 211), ("machine_word", 51 if target == "isa" else 50)]:
        text = (lib / (n + ".lem")).read_text()
        rows = re.findall(r"^assert\s+(?:\{([^}]+)\}\s*)?(\w+)\s*:", text, re.M)
        names = [name for spec, name in rows if not spec or selector in spec.split(";")]
        lemmas = re.findall(r"^lemma\s+(\w+)\s*:", text, re.M)
        if len(names) != count or lemmas != (list(LEMMAS) if n == "word" else []):
            raise SystemExit(f"unexpected source claims in {n}")
        labels[n] = names + lemmas
    flags = ["-hol", "-hol_remove_matches"] if target == "hol" else ["-isa"]
    cmd = [src / "bin/lem", *flags, "-outdir", dest, "-wl", "ign", "-wl_rename", "err"]
    env = dict(os.environ, LEMLIB=str(lib))
    subprocess.run([*cmd, "-wl_auto_import", "err", "-auxiliary_level", "none",
                    *(f.name for f in files)], cwd=lib, env=env, check=True)
    # Ask for lemmas as well as assertions in the two subjects. Their imports
    # come from the same source directory, whose complete closure was checked above.
    subprocess.run([*cmd, "-auxiliary_level", "all", "-only_auxiliary", "-no_dep_reorder",
                    *(n + ".lem" for n in labels)], cwd=lib, env=env, check=True)
    names = MODULES + [n + "Auxiliary" for n in labels]
    if target == "hol":
        paths = [dest / ("lem_" + n + "Script.sml") for n in names]
        support = [src / "hol-lib/lemScript.sml"]
    else:
        paths = [dest / ("Lem_" + n + ".thy") for n in names]
        support = [src / "isabelle-lib" / n for n in ("Lem.thy", "LemExtraDefs.thy")]
    check_bundle(paths + support, GENERATED[target])
    for f in support:
        shutil.copy(f, dest)
    return labels


def hol(dest, labels):
    for n in MODULES:
        path = dest / ("lem_" + n + "Script.sml")
        path.write_text(path.read_text().replace(
            "Lib.with_flag (computeLib.auto_import_definitions, false)",
            "HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]"))
    roots = []
    for n in labels:
        name = "lem_" + n + "Auxiliary"
        path = dest / (name + "Script.sml")
        body = path.read_text().replace("open lemLib;", "open lemTheory;")
        start = f'val _ = new_theory "{name}"'
        body = body.replace(start, start + ";\n" + (HERE / "Assertions.sml").read_text())
        if n == "word":
            body = body.replace("= store_thm(", "= word_lemma(")
            for label, laws in LEMMAS.items():
                refs = ", ".join("WordLawsTheory." + law for law in laws.split())
                method = f"simp[{refs}]"
                if label == "bitSeqFromBoolList_nothing":
                    method = "Cases >> simp[WordLawsTheory.from_list]"
                body = body.replace(f"(* Theorem: {label}*)(* your proof *) ALL_TAC", method)
        path.write_text(body)
        roots.append(name + "Theory.uo")
    includes = (HERE.parent / "numbers/Holmakefile").read_text().strip()
    (dest / "Holmakefile").write_text(includes + " $(HOLDIR)/src/real/analysis $(HOLDIR)/src/sort\n")
    shutil.copy(HERE / "WordLawsScript.sml", dest)
    subprocess.run([Path(os.environ["HOLDIR"]) / "bin/Holmake", *roots], cwd=dest, check=True)
    for n, names in labels.items():
        log = (dest / ".hol/logs" / ("lem_" + n + "AuxiliaryTheory")).read_text()
        if re.findall(r"^PROVED (\w+)$", log, re.M) != names:
            raise SystemExit(f"missing or reordered HOL4 proofs in {n}")


def isabelle(dest, labels, archive):
    if not archive or sha256(archive.read_bytes()).hexdigest() != WORD_LIB:
        raise SystemExit("supply the Isabelle2026 Word_Lib release via --word-lib")
    if subprocess.check_output(["isabelle", "version"], text=True).strip() != "Isabelle2026":
        raise SystemExit("expected Isabelle2026")
    with tarfile.open(archive) as tf:
        tf.extractall(dest.parent, filter="data")
    for n, names in labels.items():
        path = dest / ("Lem_" + n + "Auxiliary.thy")
        body = path.read_text().rstrip()
        if re.findall(r"^lemma (\w+) *:", body, re.M) != names or not body.endswith("\nend"):
            raise SystemExit(f"missing or reordered Isabelle claims in {n}")
        body = body.removesuffix("end").replace("| normalization)", "| code_simp)")
        if n == "word":
            body = body.replace('\n  "Lem_word"\n', '\n  "Lem_word"\n  "WordLaws"\n')
            for label, laws in LEMMAS.items():
                refs = " ".join("WordLaws." + law for law in laws.split())
                body = body.replace(f"(* Theorem: {label}*)(* try *) by auto", f"by (simp add: {refs})")
        audit = r"""ML \<open>
  val proofs = @{thms %s}
  fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
    null (Term.add_frees (Thm.prop_of th) []) andalso null (Term.add_vars (Thm.prop_of th) [])
  val _ = if forall closed proofs andalso null (Thm_Deps.all_oracles proofs)
          then () else error "open claim or oracle"
\<close>
end
""" % " ".join(names)
        path.write_text(body + audit)
    shutil.copy(HERE / "WordLaws.thy", dest)
    (dest / "ROOT").write_text("""session LEM = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories Lem_word Lem_machine_word Lem_wordAuxiliary Lem_machine_wordAuxiliary
""")
    subprocess.run(["isabelle", "build", "-o", "quick_and_dirty=false", "-o", "skip_proofs=false",
                    "-d", dest.parent / "Word_Lib", "-D", dest], check=True)


def compiled_matcher(repo, tmp):
    """Compile the matcher without linking interpreter-only mathematical supplies."""
    def query(names):
        return subprocess.check_output(["lake", "-q", "--wfail", "query", "--json", *names], cwd=repo)

    root = "Silmaril.Logic.Lem.Library.Word.Schemas.Linked.OperatorLaws"
    modules = [*json.loads(query([f"+{root}:transImports"])), root]
    paths = query([f"+{name}:o.export" for name in modules]).splitlines()
    if len(paths) != len(modules):
        raise SystemExit("incomplete word checker build")
    rsp = tmp / "objects.rsp"
    rsp.write_text("\n".join(json.dumps(json.loads(p), ensure_ascii=False) for p in paths))
    lib = tmp / "words.so"
    subprocess.run(["lake", "env", "leanc", "-shared", "-o", lib, f"@{rsp}"], cwd=repo, check=True)
    return f"--load-dynlib={lib}"


def lean(src, tmp, mode):
    """Install checked mathematical supplies for the link-only parts of the replay."""
    repo = HERE.parents[3]
    library = HERE.parent.relative_to(repo)
    run = ["lake", "env", "lean", "-DwarningAsError=true"]
    supplies = [library / component / "Logical.lean" for component in ("numbers", "words")]
    if mode != "lean":
        check_bundle([src / "library" / (n + ".lem") for n in MODULES], SOURCES)
        supplies.append(library.parent / "standard" / "Logical.lean")
    dll = []
    if mode == "lean-selected":
        subprocess.run(["lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Collections.Catalog.Thms",
                        "+Silmaril.Logic.Lem.Library.Word.Configuration.Thms"], cwd=repo, check=True)
        dll.append(compiled_matcher(repo, tmp))
    search = os.pathsep.join(filter(None, [str(tmp), os.getenv("LEAN_PATH")]))
    env = dict(os.environ, LEAN_PATH=search)
    for supply in supplies:
        out = tmp / supply.with_suffix(".olean")
        out.parent.mkdir(parents=True)
        subprocess.run([*run, "-o", out, supply], cwd=repo, env=env, check=True)
    entry = library / ("Word.lean" if mode == "lean" else "words/Machine.lean")
    if mode == "lean-selected":
        entry = library / "words/Selected.lean"
    flags = ["--word"] if mode == "lean-roots" else []
    subprocess.run([*run, *dll, "--run", entry, src, *flags], cwd=repo, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem tree (hol and isa need bin/lem)")
    parser.add_argument("target", choices=[*GENERATED, "lean", "lean-machine", "lean-roots", "lean-selected"])
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib tar.gz")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        if args.target in ("lean", "lean-machine", "lean-roots", "lean-selected"):
            lean(args.lem.resolve(), Path(tmp), args.target)
            return
        dest = Path(tmp) / args.target
        dest.mkdir()
        labels = generate(args.lem.resolve(), args.target, dest)
        if args.target == "hol":
            hol(dest, labels)
        else:
            isabelle(dest, labels, args.word_lib)
        for name, claims in labels.items():
            print(f"{args.target} proved {len(claims)} closed {name} claims without oracles")


if __name__ == "__main__":
    main()
