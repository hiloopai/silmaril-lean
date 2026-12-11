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
import textwrap

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "numbers"))
from replay import check_bundle, READERS, WORD_LIB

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
READBACK = {
    "isa": "5ffff250633efbc328b6e6b51b8868dad72cbb1d4a866cc86826d7d21b9630e6",
    "hol": "aca95a16db6995cc3e9320d54b362a2865d71c864fc4c0da389df22161727586",
}
QUANTIFIED = {
    "isa": "55f99f91b21c7ba150206331b5dfc5a7b691f774112c944e0eeef88ff44d4003",
    "hol": "364025532a2675dedd39c072813c7352aac05aab40cf0f2e8a2132c0e7afcffe",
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


def hol_reader():
    reader = (READERS / "observe.sml").read_text()
    reader = reader.replace("fun typ a =", 'fun typ a = if is_vartype a then ["typevar", dest_vartype a] else')
    reader = reader.replace('| _ => raise Fail "unsupported type"',
                            '| {Thy="lem_word", Tyop="bitSequence", Args=[]} => ["bitSequence"]\n'
                            '  | _ => raise Fail "unsupported type"')
    return reader + "\n" + (HERE / "Readback.sml").read_text()


def isa_reader(names):
    reader = (READERS / "Readback.ML").read_text()
    reader = reader.replace('| typ _ = error "unsupported type"',
                            '| typ (Type ("Lem_word.bitSequence", [])) = ["bitSequence"]\n'
                            '    | typ (TVar ((name, i), [s])) = ["typevar", name, string_of_int i, s]\n'
                            '    | typ _ = error "unsupported type"')
    export = (HERE.parent / "numbers" / "Readback.ML").read_text()
    return "ML \\<open>\n" + reader + "\nval proofs = @{thms " + " ".join(names) + "}\n" + export + "\\<close>\n"


def hol(dest, labels, observe=False):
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
        support = (HERE / "Assertions.sml").read_text()
        if observe and n == "word":
            support += "\n" + hol_reader()
        body = body.replace(start, start + ";\n" + support)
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


def isabelle(dest, labels, archive, observe=False):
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
            if observe:
                body += isa_reader(names)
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


def readback(path, target):
    data = path.read_bytes()
    if sha256(data).hexdigest() != READBACK[target]:
        raise SystemExit(f"unexpected {target} Word claim readback")
    return data


def certificate(dest, target, data, output):
    """Prove the literal stored terms decode to the typed matrices before saving."""
    def literal(xs):
        return textwrap.fill(json.dumps(xs), width=96, initial_indent="  ", subsequent_indent="   ",
                             break_long_words=False, break_on_hyphens=False)

    data = b"".join(data.splitlines(keepends=True)[-len(LEMMAS):])
    if sha256(data).hexdigest() != QUANTIFIED[target]:
        raise SystemExit("unexpected Word theorem readback")
    rows = [line.split() for line in data.decode("ascii").splitlines()]
    if [xs[3] for xs in rows] != list(LEMMAS):
        raise SystemExit("missing or reordered native Word lemmas")
    isa, selection = ("true", "isabelle") if target == "isa" else ("false", "hol")
    root = "Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Thms"
    lines = ["module", "", f"public import {root}", "", "@[expose] public section",
             f"namespace WordReadback.{target}", "open Silmaril.Logic.Lem Library.Word.Schemas",
             f"variable {{ss}} {{d : Standard.Linked .{selection} ss}}", ""]
    for xs, law in zip(rows, ("length", "nothing", "integer", "trim", "unbounded"), strict=True):
        name = xs[3]
        matrix = f"Printed.matrix {isa} .{law}"
        lines.extend([f"def {name} : List String :=", literal(xs), "",
                      f"theorem read_{name} : Printed.decode {isa} .{law} {name} = some ({matrix}) :=",
                      "  (Printed.decode_iff ..).mpr ⟨rfl, rfl⟩", "",
                      f"theorem holds_{name} (c : Linked.Certificate d) :",
                      f"    ({matrix}).holds (Printed.M c.exports) :=",
                      f"  Printed.{target}_read c read_{name}", ""])
    # Keep the label, argument types and formula but weaken the first quantifier.
    bad = rows[0].copy()
    bad[bad.index("All" if target == "isa" else "!")] = "Ex" if target == "isa" else "?"
    lines.extend(["def existential : List String :=", literal(bad), "",
                  f"example : (Printed.decode {isa} .length existential).isNone := by decide +kernel", "",
                  f"end WordReadback.{target}", ""])
    repo = HERE.parents[3]
    path = dest / "WordReadback.lean"
    path.write_text("\n".join(lines))
    subprocess.run(["lake", "build", "--wfail", "+" + root], cwd=repo, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", path], cwd=repo, check=True)
    shutil.copyfile(path, output)
    print(f"{target} checked five literal Word propositions in Lean and rejected an existential replacement")


def compiled_matcher(repo, tmp):
    """Compile the matcher without linking interpreter-only mathematical supplies."""
    def query(names):
        return subprocess.check_output(["lake", "-q", "--wfail", "query", "--json", *names], cwd=repo)

    modules = set()
    for name in ("Linked.OperatorLaws", "Printed.Assertions.Thms"):
        root = "Silmaril.Logic.Lem.Library.Word.Schemas." + name
        modules.update(json.loads(query([f"+{root}:transImports"])))
        modules.add(root)
    paths = query([f"+{name}:o.export" for name in sorted(modules)]).splitlines()
    if len(paths) != len(modules):
        raise SystemExit("incomplete word checker build")
    rsp = tmp / "objects.rsp"
    rsp.write_text("\n".join(json.dumps(json.loads(p), ensure_ascii=False) for p in paths))
    lib = tmp / "words.so"
    subprocess.run(["lake", "env", "leanc", "-shared", "-o", lib, f"@{rsp}"], cwd=repo, check=True)
    return f"--load-dynlib={lib}"


def lean(src, tmp, mode, rows):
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
    flags = ["--word"] if mode == "lean-roots" else rows
    subprocess.run([*run, *dll, "--run", entry, src, *flags], cwd=repo, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem tree (hol and isa need bin/lem)")
    parser.add_argument("target", choices=[*GENERATED, "lean", "lean-machine", "lean-roots", "lean-selected"])
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib tar.gz")
    parser.add_argument("--certificate", type=Path, help="check and save a Lean module for five native Word lemmas")
    parser.add_argument("--readback", type=Path, help="save all 216 kernel propositions from hol or isa")
    parser.add_argument("--compare", nargs=2, type=Path, metavar=("HOL", "ISA"),
                        help="compare two --readback files in lean-selected")
    args = parser.parse_args()
    if args.compare and args.target != "lean-selected":
        parser.error("--compare requires lean-selected")
    observe = bool(args.certificate or args.readback)
    if observe and args.target not in GENERATED:
        parser.error("--certificate and --readback require hol or isa")
    with tempfile.TemporaryDirectory() as tmp:
        if args.target in ("lean", "lean-machine", "lean-roots", "lean-selected"):
            rows = []
            if args.compare:
                for path, target in zip(args.compare, ("hol", "isa"), strict=True):
                    dest = Path(tmp) / target
                    dest.write_bytes(readback(path, target))
                    rows.append(dest)
            lean(args.lem.resolve(), Path(tmp), args.target, rows)
            return
        dest = Path(tmp) / args.target
        dest.mkdir()
        labels = generate(args.lem.resolve(), args.target, dest)
        if args.target == "hol":
            hol(dest, labels, observe)
        else:
            isabelle(dest, labels, args.word_lib, observe)
        for name, claims in labels.items():
            print(f"{args.target} proved {len(claims)} closed {name} claims without oracles")
        if observe:
            data = readback(dest / "readback", args.target)
            if [row.split()[3] for row in data.decode("ascii").splitlines()] != labels["word"]:
                raise SystemExit("missing or reordered Word claims")
            if args.certificate:
                certificate(dest, args.target, data, args.certificate)
            if args.readback:
                args.readback.write_bytes(data)


if __name__ == "__main__":
    main()
