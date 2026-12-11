"""Check pinned numerical Lem sources in Lean or prove their generated assertions."""

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
READERS = HERE.parents[1] / "emitted"
MODULES = "bool basic_classes function maybe num tuple list string assert_extra num_extra".split()
POWERS = ["gen_pow_aux", "rationalPowInteger", "realPowInteger"]
COUNTS = {"num": 367, "num_extra": 2}
# SHA-256 of the concatenated binary SHA-256 digests in the order below.
SOURCES = "d852dce4b15c101f1f24bfbdbe4a748ef0433ece1a66343cc53e6abeea52e69a"
GENERATED = {
    "isa": "6131b5a814805408b221c7836c2bb60306b888878d283f96210f55b499526fb8",
    "hol": "8ab80c9cb82bf6dab3ca70dcef08687381b67dc98f4b5e756b6a52ad4efaa441",
}
READBACK = {
    "isa": "3b817685f0126f22cbed94f3072ebf0fd7bcd0a1618a86083738e1aa73d3682a",
    "hol": "283df716c44e3af3375517c4ff5b927c8fa48fe332ab74f9d6f34c93d0271e7f",
}
FULL_READBACK = {
    "isa": "d51331e269c0491d25869b689ca4a7632cd80b27eabd56d523c6567b6acb763a",
    "hol": "192f564f974b2b2f795cb6eea0fd6176ce0bf78cd0a19d49402369e4d3ff0501",
}
HOL_SCHEMES = "e0eb527a4dfb67f5663423d294d704120b3ac43e18931804ad023643aa38315c"
WORD_LIB = "39e11c2136077e8187f0b29fcf1c8e4698b0108eabc77ee1389633a80024908b"


def check_bundle(files, expected):
    digest = sha256(b"".join(sha256(f.read_bytes()).digest() for f in files)).hexdigest()
    if digest != expected:
        raise SystemExit(f"unexpected file bundle starting with {files[0].name}: {digest}")


def generate(src, target, dest):
    lib = src / "library"
    files = [lib / (n + ".lem") for n in MODULES]
    check_bundle(files, SOURCES)
    labels = {}
    for n, count in COUNTS.items():
        labels[n] = re.findall(r"^assert\s+(?:\{.*?\}\s+)?(\w+)\s*:",
                               (lib / (n + ".lem")).read_text(), re.M)
        if len(labels[n]) != count or len(set(labels[n])) != count:
            raise SystemExit(f"unexpected source assertions in {n}")
    dest.mkdir()
    flags = ["-hol", "-hol_remove_matches"] if target == "hol" else ["-isa"]
    for level in (["none"], ["auto", "-only_auxiliary", "-no_dep_reorder"]):
        subprocess.run([src / "bin/lem", *flags, "-outdir", dest, "-wl", "ign",
                        "-wl_auto_import", "err", "-wl_rename", "err", "-auxiliary_level",
                        *level, *(f.name for f in files)], cwd=lib,
                       env=dict(os.environ, LEMLIB=str(lib)), check=True)
    names = MODULES + [n + "Auxiliary" for n in COUNTS]
    if target == "hol":
        paths = ["lem_" + n + "Script.sml" for n in names]
        support = [src / "hol-lib/lemScript.sml"]
    else:
        paths = ["Lem_" + n + ".thy" for n in names]
        support = [src / "isabelle-lib" / n for n in ("Lem.thy", "LemExtraDefs.thy")]
    check_bundle([dest / n for n in paths] + support, GENERATED[target])
    for f in support:
        shutil.copy(f, dest)
    return labels


def hol(dest, labels, observe=False):
    # Port the dynamic flag call to the pinned HOL4 API.
    for n in MODULES:
        f = dest / ("lem_" + n + "Script.sml")
        body = f.read_text()
        body = body.replace("Lib.with_flag (computeLib.auto_import_definitions, false)",
                            "HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]")
        f.write_text(body)
    roots = []
    for n in labels:
        name = "lem_" + n + "Auxiliary"
        f = dest / (name + "Script.sml")
        body = f.read_text().replace("open lemLib;", "open lemTheory;")
        start = 'val _ = new_theory "' + name + '"'
        proofs = (HERE / "Assertions.sml").read_text()
        if observe:
            reader = (READERS / "observe.sml").read_text()
            reader = reader.replace('openOut "readback"', f'openOut "{n}.fields"')
            # Reuse the checked assertion callback before exporting the original term.
            proofs += "\n" + reader + (HERE / "Readback.sml").read_text()
        laws = ["Powers.sml", "Roots.sml"] if n == "num" else ["Decimal.sml"]
        proofs += "".join((HERE / law).read_text() for law in laws)
        f.write_text(body.replace(start, start + ";\n" + proofs))
        roots.append(name + "Theory.uo")
    includes = (HERE / "Holmakefile").read_text().strip()
    (dest / "Holmakefile").write_text(includes + " $(HOLDIR)/src/real/analysis $(HOLDIR)/src/sort\n")
    subprocess.run([Path(os.environ["HOLDIR"]) / "bin/Holmake", *roots], cwd=dest, check=True)
    mapped = Counter()
    for n, names in labels.items():
        log = (dest / ".hol/logs" / ("lem_" + n + "AuxiliaryTheory")).read_text()
        rows = re.findall(r"^PROVED (\w+) (.*)$", log, re.M)
        if [k for k, _ in rows] != names:
            raise SystemExit(f"missing or reordered HOL4 proofs in {n}")
        mapped.update(",".join(sorted(aliases.split(","))) for _, aliases in rows)
    if mapped != {"": 367, "Denominator,Numerator": 2}:
        raise SystemExit(f"unexpected HOL4 interpretations: {mapped}")
    print("HOL4 proved 367 closed assertions and 2 with RATN and integer RATD.")


def isa_method(match):
    statement, name = match.groups()
    if name == "integer_test29":
        method = ("unfolding integerSqrt_def by (rule floor_unique) "
                  "(auto intro!: real_le_rsqrt real_less_lsqrt)")
    elif name.startswith("integerOfString_test_"):
        method = "by (simp add: integerOfString_def integerOfChar_def)"
    else:
        method = "by ((auto; fail) | code_simp)"
    return statement + method


def isabelle(dest, labels, archive, observe=False):
    if sha256(archive.read_bytes()).hexdigest() != WORD_LIB:
        raise SystemExit("expected the Word_Lib release for Isabelle2026")
    with tarfile.open(archive) as tf:
        tf.extractall(dest.parent, filter="data")
    if subprocess.check_output(["isabelle", "version"], text=True).strip() != "Isabelle2026":
        raise SystemExit("expected Isabelle2026")
    for n, names in labels.items():
        f = dest / ("Lem_" + n + "Auxiliary.thy")
        body = f.read_text().rstrip()
        pattern = re.compile(r'^(lemma (\w+) *:\n".*?"\n)by \(\(auto; fail\) \| normalization\)',
                             re.S | re.M)
        if [m[2] for m in pattern.finditer(body)] != names or not body.endswith("\nend"):
            raise SystemExit(f"unexpected Isabelle assertions in {n}")
        body = pattern.sub(isa_method, body.removesuffix("end"))
        audit = r"""ML \<open>
  val proofs = @{thms %s}
  fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
    null (Term.add_frees (Thm.prop_of th) []) andalso null (Term.add_vars (Thm.prop_of th) [])
  val _ = if forall closed proofs andalso null (Thm_Deps.all_oracles proofs)
          then () else error "open assertion or oracle"
\<close>
end
""" % " ".join(names)
        if observe:
            reader = (READERS / "Readback.ML").read_text()
            reader = reader.replace('Path.basic "readback"', f'Path.basic "{n}.fields"')
            export = (HERE / "Readback.ML").read_text()
            audit = audit.replace(r"\<close>", reader + export + r"\<close>")
        f.write_text(body + audit)
    shutil.copy(HERE / "NumberLaws.thy", dest)
    (dest / "ROOT").write_text("""session Lem_Number_Assertions = HOL +
  sessions "HOL-Library" "HOL-Combinatorics" "Word_Lib"
  theories Lem_numAuxiliary Lem_num_extraAuxiliary NumberLaws
""")
    subprocess.run(["isabelle", "build", "-d", dest.parent / "Word_Lib", "-d", dest,
                    "Lem_Number_Assertions"], check=True)
    print("Isabelle2026 proved 369 closed assertions without oracles.")


def check_schemes(data):
    if sha256(data).hexdigest() != HOL_SCHEMES:
        raise SystemExit("unexpected HOL4 declarations in the numerical assertions")
    return data


def readback(dest, labels, target, out, include_words=False, schemes=None):
    profile = "hol" if target == "hol" else "isabelle"
    prefix = "lem_" if target == "hol" else "Lem_"
    expected = []
    rows = []
    for module, names in labels.items():
        for label in names:
            theory = prefix + module + "Auxiliary"
            expected.append([profile, "claim", theory, label])
            if target == "hol" and label in ("rational_test28", "rational_test29"):
                expected.append([profile, "open", theory, label])
        rows.extend((dest / (module + ".fields")).read_text().splitlines())
    headers = [row.split()[:4] for row in rows]
    if headers != expected or len(rows) != (371 if target == "hol" else 369):
        raise SystemExit("unexpected numerical readback headers")
    def checked(lines, expected_hash):
        data = ("\n".join(lines) + "\n").encode()
        if sha256(data).hexdigest() != expected_hash:
            raise SystemExit("numerical kernel terms differ from the pinned readback")
        return data

    full = checked(rows, FULL_READBACK[target])
    nonword = [row for row, h in zip(rows, headers) if "int32" not in h[3] and "int64" not in h[3]]
    subset = checked(nonword, READBACK[target])
    if target == "hol":
        declarations = check_schemes(b"".join((dest / ("lem_" + m + "Auxiliary.schemes")).read_bytes()
                                              for m in labels))
        if schemes:
            schemes.write_bytes(declarations)
    out.write_bytes(full if include_words else subset)
    print(f"Read back {len(rows if include_words else nonword)} numerical terms from {profile}.")


def lean(src, tmp, options, driver="Link.lean"):
    """Typecheck original sites. Mathematical operations have no evaluator."""
    lib = src / "library"
    check_bundle([lib / (n + ".lem") for n in MODULES], SOURCES)
    repo = HERE.parents[3]
    here = HERE.relative_to(repo)
    out = tmp / here / "Logical.olean"
    out.parent.mkdir(parents=True)
    run = ["lake", "env", "lean", "-DwarningAsError=true"]
    subprocess.run([*run, "-o", out, here / "Logical.lean"], cwd=repo, check=True)
    search = os.pathsep.join(filter(None, [str(tmp), os.getenv("LEAN_PATH")]))
    subprocess.run([*run, "--run", here / driver, lib, *options], cwd=repo,
                   env=dict(os.environ, LEAN_PATH=search), check=True)


def joint_model(target, group, labels, count):
    """Collect the individually checked rows and exhibit one model for all of them."""
    if target == "hol":
        entries = [f"⟨fields_claim_{k}, resolved_{k}, claim_{k}⟩" for k in labels]
        api, prop = "Cartesian", f"∃ m, Cartesian.Satisfied {group} m"
    else:
        entries = [f"⟨fields_claim_{k}, claim_{k}⟩" for k in labels]
        api, prop = "Slots", f"∃ N, Slots.Satisfied.{{0}} ({group}.map Subtype.val) N"
    return [f"def {group} : List {api}.Certified := [\n  " + ",\n  ".join(entries) + "]",
            f"theorem {group}_count : {group}.length = {count} := rfl",
            f"theorem {group}_joint : {prop} := {api}.joint {group}"]


def numerical_model(target, labels):
    """All closed claims, and separately both free-parameter HOL4 expressions."""
    if target == "hol":
        args = "numerical raw_negative raw_reduced"
        api, prop = "Joint.Hol", f"∃ m, Joint.Hol.Satisfied {args} m"
    else:
        args = "numerical"
        api, prop = "Joint.Slots", "∃ N, Joint.Slots.Satisfied.{0} (numerical.map Subtype.val) N"
    extension = []
    if target == "hol":
        extension.append(f"theorem numerical_extends (m : Joint.Hol.Meaning) (P : Silmaril.Logic.HOL4.Signature Joint.Hol.O) : "
                         f"(∃ n, (Joint.Hol.kernel n).restrict P = (Joint.Hol.kernel m).restrict P ∧ "
                         f"Joint.Hol.SatisfiedOn {args} n) ↔ Joint.Hol.Compatible (Joint.Hol.used {args}) P m := "
                         f"Joint.Hol.extend_joint_iff {args} m P")
    fields = "numerical.map " + ("Joint.Hol.Certified.row" if target == "hol" else "Subtype.val")
    t = "hol" if target == "hol" else "isabelle"
    return [f"def numerical : List {api}.Certified := [\n  " + ",\n  ".join(labels) + "]",
            "theorem numerical_count : numerical.length = 369 := rfl",
            f"theorem numerical_joint : {prop} := {api}.joint {args}",
            f"theorem numerical_sources {{ss}} {{d : Standard.Linked .{t} ss}} {{b}} "
            f"(ok : Joint.check d b ({fields})) : Joint.Verified d ({fields}) ∧ {prop} := "
            f"{api}.complete {args} ok", *extension]


def kernel_claims(tmp, target, data, schemes=None, projection_lib=None):
    """Prove the interpretation of every literal native row in Lean's kernel."""
    dest = tmp / "Numbers.lean"
    full = sha256(data).hexdigest() == FULL_READBACK[target]
    script = ["module"]
    if full or projection_lib:
        import projections
    if projection_lib:
        check_bundle([projection_lib / (n + ".lem") for n in MODULES], SOURCES)
        script.append(projections.IMPORTS)
    if full:
        script.append("public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Thms")
    script.append("""public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
import all Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs
import all Init.Data.Repr

open Silmaril.Logic.Lem Standard.VerifiedTargets.Emitted Library.Numbers.Emitted
open scoped Shallow
set_option maxRecDepth 16384
@[expose] public section
""")
    isa = "true" if target == "isa" else "false"
    namespace = "NumReadback." + target
    script.append(f"namespace {namespace}")
    if schemes:
        for j, line in enumerate(check_schemes(schemes.read_bytes()).decode().splitlines()):
            thy, name, *body = line.split()
            script.append(f"theorem principal_{j} : Joint.Hol.principal? ⟨{json.dumps(thy)}, {json.dumps(name)}⟩ "
                          f"= some {json.dumps(body)} := by lem_rfl")
    fixed, discrete, numerical = [], [], []
    rows = data.decode().splitlines()
    for line in rows:
        xs = line.split()
        _, kind, _, label = xs[:4]
        name = f"{kind}_{label}"
        fields = "fields_" + name
        script.append(f"def {fields} : Fields := {json.dumps(xs)}")
        if label in ("rational_test28", "rational_test29"):
            reader = "projection"
            c = ".negative" if label == "rational_test28" else ".reduced"
            if kind == "open":
                script.append(f"theorem {name} : Native.readOpen {c} {fields} = "
                              f"some (Native.raw {c}) := by lem_rfl")
            else:
                script.append(f"theorem read_{name} : read (Native.table {isa}) ({fields}.take 4) .bool "
                              f"{fields} = some (Native.closed {isa} {c}) := by lem_rfl")
                script.append(f"theorem {name} (z : Rat) : (Native.table {isa}).truth? "
                              f"(Native.model {isa} z) {fields} = some true := by\n"
                              f"  rw [ImportsTable.truth?, read_{name}]; exact congrArg some (Native.closed_eq {c} z {isa})")
        elif label.startswith("real_test") or label == "integer_test29":
            reader = "real"
            script.append(f"theorem {name} : (Reals.table {isa}).truth? (Reals.model {isa}) "
                          f"{fields} = some true := Reals.readTruth_eq (by lem_rfl)")
        else:
            reader = "discrete"
            discrete.append(label)
            script.append(f"theorem {name} : (Arithmetic.table {isa}).truth? Arithmetic.model "
                          f"{fields} = some true := by lem_rfl")
        if full and kind == "open":
            script.append(f"def raw_{c[1:]} : Joint.Hol.Raw {c} := ⟨{fields}, {name}, by lem_rfl⟩")
        if full and kind == "claim":
            proof = f"({name} 0)" if reader == "projection" else name
            resolution = ", by lem_rfl" if target == "hol" else ""
            api = "Hol" if target == "hol" else "Slots"
            script.append(f"def row_{label} : Joint.{api}.Certified := "
                          f"⟨⟨.{reader}, {fields}⟩{resolution}, Joint.Row.truth {proof}⟩")
            numerical.append(f"row_{label}")
        if full and ("int32" in label or "int64" in label):
            fixed.append(label)
            if target == "hol":
                script.append(f"theorem resolved_{label} : (Cartesian.resolve? Cartesian.scalar "
                              f"(Cartesian.signature Cartesian.scalar) {fields}).isSome := by lem_rfl")
    if full:
        script.extend(numerical_model(target, numerical))
        script.append(projections.installations(target, numerical))
        script.extend(joint_model(target, "fixed", fixed, 136))
        if target == "isa":
            script.extend(joint_model(target, "discrete", discrete, 329))
    if projection_lib:
        script.append(projections.proof(projection_lib, target))
    script.append(f"end {namespace}")
    dest.write_text("\n\n".join(script) + "\n")
    stack = ["-s", "256000"] if projection_lib else []
    subprocess.run(["lake", "env", "lean", *stack, "-DwarningAsError=true", "--root=" + str(tmp),
                    "-o", dest.with_suffix(".olean"), dest], cwd=HERE.parents[3], check=True)
    print(f"Lean kernel checked {len(rows)} native rows for {target}.", flush=True)
    if projection_lib:
        print("Lean kernel checked both named source projections on the three-file slice.", flush=True)
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lem", type=Path, help="pinned Lem tree (hol and isa need bin/lem)")
    parser.add_argument("target", choices=[*GENERATED, "lean", "agreement", "paired"])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--focus", dest="mode", action="store_const", const="--focus",
                      help="check power declarations, selected printers and downstream assertions in Lean")
    mode.add_argument("--extra", "--full-imports", dest="mode", action="store_const", const="--full-imports",
                      help="check Num_extra and all ten unchanged files with lean or agreement")
    parser.add_argument("--powers", nargs="*", choices=POWERS,
                        help="restrict the Lean replay to these recursive groups (default: all)")
    parser.add_argument("--word-lib", type=Path, help="Isabelle2026 Word_Lib tar.gz")
    parser.add_argument("--readback", type=Path, help="save native nonword kernel terms to this file")
    parser.add_argument("--include-words", action="store_true", help="include all 136 int32 and int64 claims in --readback")
    parser.add_argument("--fields", type=Path, help="pinned native readback to check against the source")
    parser.add_argument("--certificate", type=Path, help="save the replayable Lean kernel proofs for --fields")
    parser.add_argument("--kernel-projections", action="store_true",
                        help="also prove rational_test28 and 29 on a pinned source slice in the full certificate")
    parser.add_argument("--schemes", type=Path,
                        help="write HOL4 principal types on full readback or check them in full paired replay")
    args = parser.parse_args()
    if args.schemes and not (args.target == "paired" or (args.target == "hol" and args.include_words)):
        parser.error("--schemes requires full HOL4 readback or paired replay")
    if args.kernel_projections and args.target != "paired":
        parser.error("--kernel-projections requires a full paired replay")
    if args.certificate and args.target != "paired":
        parser.error("--certificate requires paired")
    if (args.target == "paired") != (args.fields is not None):
        parser.error("paired requires --fields, which only applies to paired")
    if args.include_words and not args.readback:
        parser.error("--include-words requires --readback")
    if args.readback and args.target not in GENERATED:
        parser.error("--readback requires hol or isa")
    if args.target == "agreement":
        if args.powers is not None or args.mode not in (None, "--full-imports"):
            parser.error("agreement accepts only the complete Num or --full-imports")
    elif args.target != "lean" and (args.powers is not None or args.mode):
        parser.error("source selection flags apply only to Lean checks")
    if args.powers is not None and args.mode == "--full-imports":
        parser.error("--extra and --full-imports require the complete Num file")
    if args.target == "isa" and not args.word_lib:
        parser.error("isa requires --word-lib")
    with tempfile.TemporaryDirectory() as tmp:
        if args.target == "paired":
            fields = args.fields.read_bytes()
            digest = sha256(fields).hexdigest()
            full = digest in FULL_READBACK.values()
            hashes = FULL_READBACK if full else READBACK
            target = next((k for k, v in hashes.items() if v == digest), None)
            if not target:
                raise SystemExit("expected one complete pinned HOL4 or Isabelle numerical readback")
            checked = Path(tmp) / "native.fields"
            if args.schemes and not (full and target == "hol"):
                parser.error("--schemes applies only to the full HOL4 readback")
            if args.kernel_projections and not full:
                parser.error("--kernel-projections requires a full paired replay")
            lib = args.lem.resolve() / "library" if args.kernel_projections else None
            certificate = kernel_claims(Path(tmp), target, fields, args.schemes, lib)
            checked.write_bytes(fields)
            lean(args.lem.resolve(), Path(tmp), [target, checked, "full" if full else "nonword"], driver="Paired.lean")
            if args.certificate:
                shutil.copyfile(certificate, args.certificate)
            return
        if args.target == "lean":
            powers = POWERS if args.powers is None else args.powers
            lean(args.lem.resolve(), Path(tmp), powers + ([args.mode] if args.mode else []))
            return
        if args.target == "agreement":
            lean(args.lem.resolve(), Path(tmp), [args.mode] if args.mode else [], driver="Agreement.lean")
            return
        dest = Path(tmp) / args.target
        labels = generate(args.lem.resolve(), args.target, dest)
        if args.target == "hol":
            hol(dest, labels, bool(args.readback))
        else:
            isabelle(dest, labels, args.word_lib, bool(args.readback))
        if args.readback:
            readback(dest, labels, args.target, args.readback, args.include_words, args.schemes)


if __name__ == "__main__":
    main()
