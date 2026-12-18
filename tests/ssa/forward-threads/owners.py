"""Select earlier public headers and names in Neel Krishnaswami's forward thread proofs."""

from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re
import sys

import threads

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "free-shown"))
import shown

ROOT = "Silmaril.SSA.Krishnaswami"
DOC = Path("docs/ssa/ssa-v2")
NAMES = Path("tests/ssa/forward-names/owners")
EDITIONS = {
    "15c66f83": "ForwardStep.Thread",
    "0ec8184a": "ForwardHeap.Product",
    "30ccd958": "ForwardHeap.Thread",
    "cf4d4394": "StageInvariant.Thread",
    "f0941925": "FwdEnvRest.Thread",
    "086d6bf5": "ForwardNames.Thread",
    "96c4f21a": "ForwardNames.StandIns",
}
HISTORY = {
    DOC / "forward-step-15c66f83-names.tsv": "6e6608a38f14a139e3bda1ec97797d886430fe8274b0986cc87e36285a397217",
    DOC / "forward-heap-0ec8184a-names.tsv": "742ae280bb174dbed46c439f2b415641c26835e2f5718fba8831d7c19f453490",
    DOC / "forward-heap-30ccd958-names.tsv": "3489b986796feca8368f813dc517da4332d937e6d1bfb7103e06ac792def3c2f",
    DOC / "stage-invariant-names.tsv": "dbc4e591752751d1c607eb6bc38f91220fae1259d49af68c5ddcd6a29cb984fa",
    NAMES / "f0941925.tsv": "f6ae90598b681084af8fcd860b63483e083f9c4e34ef45b5ef714b5c0f27ea6f",
    NAMES / "086d6bf5.tsv": "d9977debea978071fc6465989a6ef975d031cb2a2e8ad150db3afc32e1f5c350",
    NAMES / "96c4f21a.tsv": "e420a679d91fb00ee50704265d41ce3711cc18123d4ca00c5561b396b51b99bc",
}


def read_history():
    rows = {}
    for path, expected in HISTORY.items():
        data = path.read_bytes()
        if sha256(data).hexdigest() != expected:
            raise ValueError("Changed owner map " + str(path))
        for line in data.decode().splitlines()[1:]:
            stem, src, dest, k = line.split("\t")
            rows[src] = stem, dest, k
    return rows


def headers(history):
    names = {
        "PoolResume": "", "PoolColours": "PoolColours", "PoolSidesOne": "PoolScript",
        "PoolUnifRuns": "UnifRuns", "PoolLawAhead": "Extensions", "PoolNomBeside": "",
        "PoolTight": "UnifForward", "PoolSidesPE": "UnifForward",
    }
    names.update({"PoolLazy" + n: "FreeShown" for n in (
        "BackInvStep", "BackInvThr", "BackShared", "BackAux", "PreKeep", "PreStart",
        "FwdContLem", "BackCase", "BackHeap")})
    modules = {s: ROOT + name + ".Thread." + s + ".Thms" for s, name in names.items()}
    for version, subtopic in EDITIONS.items():
        for stem, target, _ in history.values():
            if target.startswith(threads.namespace(version) + "."):
                modules[stem] = ROOT + subtopic + "." + stem + ".Thms"
    return modules


def opens(history, pin, stem, text):
    base = ["open _root_.SSA.Pool Nom SepAlg", "open scoped Pointwise ProdAlg",
            "open _root_.SSA.Ve2a996fe.SC.Pool"]
    # Scope only the helpers used by this file. In particular, never open an
    # earlier FwdAt in a file defining or using the new FwdAt.
    tokens = re.findall(r"[\w']+(?:\.[\w']+)*", re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S))
    refs = defaultdict(set)
    for token in tokens:
        while token:
            if token in {"LibSt", "LbThr", "tk", "tk_subset_left", "stripTok", "markHeld", "stripTok_empty", "markHeld_empty",
                         "stripTok_smul", "markHeld_smul", "Rd", "Colours", "RStart", "Rounds"}:
                refs["SSA.SC.Pool"].add(token)
            if token in {"GivenChainOk", "StageOk", "sdDark", "Env.roundEnv"}:
                refs[threads.namespace("79f482db")].add(token)
            if token in {"PEHyp", "sdSys", "Env.tight_move", "Env.tight"}:
                refs[threads.namespace("c314fd3e")].add(token)
            key = threads.POOL + token
            if key in history:
                _, dest, kind = history[key]
                ver = dest.split(".")[1][1:]
                if (ver in EDITIONS or ver == "4e6bef02") and ver != pin[:8] and kind not in {"ctor","rec","helper","projection"}:
                    refs[threads.namespace(ver)].add(token)
            token = token.rpartition(".")[0]
    if pin == threads.FIRST:
        base[2] += " hiding FwdAt FwdMoveTo FwdMoveThrOk"
    for ns, keys in sorted(refs.items()):
        base.append("open _root_." + ns + " (" + " ".join(sorted(keys)) + ")")
    return base


def adapt(stem, text):
    # Use the new shown part and the originally declared carrier separately.
    text = shown.adapt(stem, "", text)
    text = re.sub(r"(?<![.\w])([\w']+\.env|o[\w']*)\.noFree\b", r"(LibSt.noFree \1)", text)
    text = re.sub(r"(?<![.\w])(x[\w']*)\.noFree\b", r"(LzSt.noFree \1)", text)
    text = re.sub(r"\((θ'? • o'?)\)\.noFree", r"(LibSt.noFree (\1))", text)
    text = re.sub(r"\b(hR|hround|hat\.round)\.out_empty", r"RoundPool.out_empty \1", text)
    for before, after in [
        ("congrArg LzSt.prod", "congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.prod"),
        ("BigJoin.of_image", "SSA.V35c1ddb8.BigJoin.of_image"),
        ("tk_subset_right", "SSA.SC.Pool.tk_subset_right"),
        ("x.ftbOut", "LzSt.ftbOut x"),
        ("hat.proph.ftb_out", "Proph.ftb_out hat.proph"),
        ("hNb.tight", "(SSA.Vc314fd3e.SC.Pool.Env.Named.tight hNb)"),
        ("(Env.roundEnv M sem E F).liberal M sem", "SSA.SC.Pool.Env.liberal M sem (Env.roundEnv M sem E F)"),
    ]:
        text = text.replace(before, after)
    # Reduce the imported label functions without generating a second
    # family of equation lemmas and match congruences in each edition.
    text = text.replace("simp [MvLbl.given, Lbl.given]", "delta MvLbl.given Lbl.given; simp")
    text = text.replace("by simp [MvLbl.given]", "by delta MvLbl.given; simp")
    text = text.replace("simp [MvLbl.made, Lbl.made] at hm", "delta MvLbl.made Lbl.made at hm; simp at hm")
    return text


def split(editions, history):
    old = headers(history)
    changed = threads.depends_on_state(threads.records(editions[threads.LAST]))
    later = {k: row for k, row in history.items() if k.removeprefix(threads.POOL) not in changed}

    def scope(pin, stem, material):
        return opens(history if pin == threads.FIRST else later, pin, stem, material)

    return threads.split(editions, old, scope, adapt, shown.render)
