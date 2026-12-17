"""Check Neel Krishnaswami's three forward increments using only local Git objects."""

import csv
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = "cf4d43945702a529c117269f94400e52b738a116"
PINS = (
    "f0941925ff744392f35ff862be1fee22e9cd6ad8",
    "086d6bf5475828856f8feeec52f913435c46d3e7",
    "96c4f21acce798cf04d904aef15fc5d696b0917c",
)
DOC = Path("docs/ssa/ssa-v2")
TEST = Path("tests/ssa/forward-names")
THREAD = "lean/SSA/SC/Thread/"
POOL = "SSA.SC.Pool."
TOPICS = ("KrishnaswamiFwdEnvRest/Thread", "KrishnaswamiForwardNames/Thread",
          "KrishnaswamiForwardNames/StandIns")
DECL = re.compile(r"^(private |noncomputable )?(def|abbrev|structure|inductive|theorem|instance) (\S+)")


@lru_cache(None)
def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", sys.argv[1], *args],
                                   env=dict(os.environ, GIT_ALLOW_PROTOCOL=""))


def read(pin, path):
    return git("cat-file", "blob", pin + ":" + path)


def delta(prev, pin):
    table = DOC / "delta-fwd-env-rest.tsv" if pin == PINS[0] else TEST / f"delta-{pin[:8]}.tsv"
    lines = ["source_path\tbefore_sha256\tafter_sha256"]
    for row in git("diff", "--name-status", prev, pin, "--", "lean").decode().splitlines():
        op, path = row.split("\t")
        check(op in ("M", "A"), path)
        before = "-" if op == "A" else hashlib.sha256(read(prev, path)).hexdigest()
        lines.append("\t".join([path, before, hashlib.sha256(read(pin, path)).hexdigest()]))
    check(lines == table.read_text().splitlines(), f"Wrong Lean delta at {pin}")


def declarations(text):
    # The selected declarations are top-level. Preserve indentation in tactic blocks.
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"(?<!\w)proof_", "", text)
    for part in re.split(r"\n(?=[a-z])", text):
        match = DECL.match(part)
        if match:
            prefix, kind, name = match.groups()
            yield name, (kind, prefix == "private ", part.strip())


def split(text):
    depth = 0
    for i, c in enumerate(text):
        if depth == 0 and (text.startswith(" :=", i) or text.startswith(" where\n", i)):
            return text[:i], text[i:]
        depth += (c in "([{") - (c in ")]}")
    raise ValueError("No body for " + text.splitlines()[0])


def adapt(s, m, historical):
    """Local qualifications and nightly tactic adjustments, before proof forwarding."""
    s = re.sub(r'(?<![.\w])(Env|Lbl) 𝔸 W Fml', r'SSA.SC.Pool.\1 𝔸 W Fml', s)
    owner = "" if historical else "SSA.Vf0941925.SC.Pool."
    s = s.replace("hat.proph.ftb_out hpre", owner + "Proph.ftb_out hat.proph hpre")
    s = s.replace("x.ftbOut ", owner + "LzSt.ftbOut x ")
    if historical:
        s = s.replace("hat.ftb_inv hρ", "FwdAt.ftb_inv hat hρ")
    else:
        s = re.sub(r'\bif_neg\b', 'ite_eq_right', s)
        s = re.sub(r'\bif_pos\b', 'ite_eq_left', s)
        s = s.replace('all_goals rfl', 'rfl')
    if 'theorem fwdThr_out_skel' in s:
        i = s.index("  have hat' := fwdAt_reperm hat hag")
        s = s[:i] + s[i:].replace('LzSt.ftbOut x xp xg', 'LzSt.ftbOut (Q := LibSt 𝔸 S W Fml Y E.Q) x xp xg')
    s = s.replace('SSA.SC.Pool.Env ', 'SSA.Pool.Env ').replace('SSA.SC.Pool.Lbl ', 'SSA.Pool.Lbl ')
    s = s.replace('SSA.SC.Pool.Env.Named.mono', 'SSA.Pool.Env.Named.mono')
    s = s.replace('E.liberal M sem F', 'SSA.SC.Pool.Env.liberal M sem E F')
    for n in ['LbThr', 'tk_subset_right', 'stripTok_smul', 'FinPerm.mul_swap_conj', 'Env.Named.liberal']:
        s = re.sub(r'(?<![.\w])' + re.escape(n) + r'\b', 'SSA.SC.Pool.' + n, s)
    s = s.replace('BigJoin.of_image', 'SSA.V35c1ddb8.BigJoin.of_image')
    s = s.replace("(Env.roundEnv M sem E F).liberal M sem", "SSA.SC.Pool.Env.liberal M sem (Env.roundEnv M sem E F)")
    s = s.replace("Env.roundEnv", "SSA.V79f482db.SC.Pool.Env.roundEnv")
    s = s.replace("BigJoin.of_all_emp", "SSA.V35c1ddb8.BigJoin.of_all_emp")
    s = s.replace("apply Env.Named.lazy", "apply SSA.Ve2a996fe.SC.Pool.Env.Named.lazy")
    s = s.replace("congrArg tk ", "congrArg SSA.SC.Pool.tk ")
    if historical:
        s = s.replace("apply fwdAt_start_at", "apply SSA.V0ec8184a.SC.Pool.fwdAt_start_at")
    s = s.replace("lb.ent", "(SSA.V292a0645.SC.Pool.Lbl.ent lb)")
    for o in ["(θ' • o')", "(θ' • o)", 'x.env', 'ol', 'old', 'o', "o'"]:
        s = s.replace(o + '.noFree', f'(LibSt.noFree {o})')
    for a in ["x", "x'"]:
        s = s.replace(a + '.noFree', f'(LzSt.noFree {a})')
    for n in ['shown', 'shown_start', 'shown_of_empty']:
        s = re.sub(r'\bLzSt\.' + n + r'\b', 'SSA.Ve2a996fe.SC.Pool.LzSt.' + n, s)
    s = s.replace("sn :\n          LzSt", "sn : LzSt")
    s = re.sub(r"(x'?|\((?:LzSt\.(?:start|noFree)|(?:SSA.Vf0941925.SC.Pool.)?LzSt.ftbOut) [^\n]*?\))\.shown\b",
             r"(SSA.Ve2a996fe.SC.Pool.LzSt.shown \1)", s)
    s = s.replace('LzSt.mk.injEq', 'SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq')
    s = s.replace('congrArg LzSt.prod', 'congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.prod')
    s = s.replace("congrArg LzSt.seen", "congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.seen")
    s = s.replace('hR.drop', 'RoundPool.drop hR')
    for rec, kind, field in [("hat.round", "RoundPool", "out_empty"), ("hR", "RoundPool", "out_empty"), ('hround', 'RoundPool', 'out_empty'),
                           ('hP', 'PreStart', 'names'), ('ha', 'TAct', 'dom_sub'), ('hs', 'Step', 'doms'), ('hst', 'Step', 'doms')]:
        s = s.replace(f'{rec}.{field}', f'({kind}.{field} {rec})')
    s = s.replace('hs.learnt hI', 'Step.learnt hI hs')
    if m == "PoolLazyFwdEnvERestC":
        s = s.replace("(by simp [MvLbl.given])", "(by unfold MvLbl.given; simp)")
    if m == "PoolLazyFwdKey":
        s = s.replace("    simp only [Finset.mem_union, MvLbl.made, ",
                    "    unfold MvLbl.made\n    simp only [Finset.mem_union, ")
        s = s.replace("| fork => simp [MvLbl.made, Lbl.made] at hm",
                    "| fork => unfold MvLbl.made Lbl.made at hm; simp at hm")
    if m == 'PoolLazyFwdEnvLem':
        s = re.sub(r"^    rw \[hb(?:, h0)?\]$", r"\g<0>\n    unfold cfg0", s, flags=re.M)
        s = s.replace('simp only [inv_smul_smul] at this', 'rw [inv_smul_smul] at this')
    if m == 'PoolLazyFwdContStart':
        s = s.replace(" with hlz\n", """ with hlz
  have given : lz.given = {θ s} ∪ (supp (τz (θ • zz)) ∪
      (supp (θ • rp) ∪ supp (σ.tok.val (θ s)))) := rfl
""").replace('simp [hlz, MvLbl.given', 'simp [given')
    s = re.sub(r'(?<!\.)SC.Pool.FwdAt', 'V0ec8184a.SC.Pool.FwdAt', s)
    s = re.sub(r'(?<!\.)SC.Pool.NotGiven', 'Vcf4d4394.SC.Pool.NotGiven', s)
    s = re.sub(r"(?<![.\w])(backInv_thr_out|backInv_thr_own|backInv_env_E)\b", r"SSA.V30ccd958.SC.Pool.\1", s)
    if historical:
        names = set(row["source_name"].removeprefix(POOL) for row in
                    rows(DOC / "forward-heap-0ec8184a-names.tsv")
                    if row["public_name"].startswith("SSA.V0ec8184a."))
        s = re.sub(r"(?<![.\w])Fwd[A-Z]\w*(?![.\w])",
                   lambda r: "SSA.V0ec8184a.SC.Pool." + r[0] if r[0] in names else r[0], s)
    return s


def compare(prev, pin, topic):
    historic = pin == PINS[0]
    navigation = DOC / "fwd-env-rest-names.tsv" if historic else TEST / (pin[:8] + ".tsv")
    named = rows(navigation)
    listed = {(r["module"], r["source"].removeprefix(POOL)): r for r in named}
    check(len(listed) == len(named), "Repeated table entry")
    changed = {k for k, r in listed.items() if r["port"].startswith("SSA.V" + pin[:8] + ".")}
    names = {(r["module"], r["source_name"].removeprefix(POOL)) for r in
             rows(TEST / "owners" / (pin[:8] + ".tsv")) if r["kind"] in
             ("def", "abbrev", "structure", "theorem")}
    check(changed == names, "Revision and owner tables disagree")
    actual = {}
    files = git("ls-tree", "-r", "--name-only", pin, "--", THREAD).decode().splitlines()
    for path in files:
        m = Path(path).stem
        if not re.fullmatch(r"PoolLazy(Fwd\w*|S4|S4Inv|S4Frame)", m):
            continue
        if historic and m not in {stem for stem, _ in changed}:
            continue
        mod = dict(declarations(read(pin, path).decode()))
        inherited = [n for n, (_, private, _) in mod.items() if not private and (m, n) not in changed]
        if inherited:
            older = dict(declarations(read(prev, path).decode()))
            for n in inherited:
                check(mod[n] == older.get(n), f"Changed source reused at {m}.{n}")
        actual.update({(m, n): d for n, d in mod.items()})
    check({k for k, (_, priv, _) in actual.items() if not priv} == listed.keys(), "Source inventory differs")
    for key, row in listed.items():
        check(actual[key][0] == row["kind"], f"Wrong kind at {key}")
    checked = set()
    for prefix in ("Silmaril/SSA", "Silmaril/Proofs/SSA"):
        impl = "Proofs" in prefix
        for file in sorted((Path(prefix) / topic).rglob("*.lean")):
            m = file.stem if impl else file.parent.name
            for n, (kind, private, text) in declarations(file.read_text()):
                key = (m, n)
                tag = (key, impl)
                check(tag not in checked and (private or key in changed), f"Unexpected entry {tag}")
                checked.add(tag)
                orig, priv, raw = actual[key]
                check((orig, priv) == (kind, private), f"Wrong kind or visibility at {key}")
                if not private:
                    check(listed[key]["implementation" if impl else "header"] ==
                          ".".join(file.with_suffix("").parts), f"Wrong module for {key}")
                expected = adapt(raw, m, historic)
                if kind == "theorem":
                    # Compare the public signature and the entire hidden proof.
                    # The compiler also checks the implicit parameters and forwarding term.
                    text = split(text)[int(impl)]
                    expected = split(expected)[int(impl)]
                check(text == expected, f"Changed {kind} in {file} at {n}")
    needed = {(k, False) for k in changed} | {(k, True) for k in changed if actual[k][0] == "theorem"}
    needed |= {(k, True) for k, (_, priv, _) in actual.items() if priv and
               (k[0] == "PoolLazyFwdTok" or (pin == PINS[1] and k[0] == "PoolLazyFwdKey"))}
    check(needed == checked, f"Missing or extra declaration at {needed ^ checked}")
    print(pin[:8], len(listed), "source names,", len(checked), "split declarations")


if __name__ == "__main__":
    for prev, pin, topic in zip((BASE, *PINS), PINS, TOPICS):
        delta(prev, pin)
        compare(prev, pin, topic)
