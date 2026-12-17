"""Source comparison for Neel Krishnaswami's SC definition and proof scripts."""

from functools import lru_cache
from pathlib import Path
import re

TOPIC = Path("SSA/KrishnaswamiRoTot/SC")


def body(block):
    depth = 0
    for i, c in enumerate(block):
        if depth == 0 and block.startswith(":=", i):
            return block[i + 2:].strip()
        depth += int(c in "([{⟨") - int(c in ")]}⟩")
    raise ValueError(block.splitlines()[0])


@lru_cache(None)
def blocks(path):
    """Select declarations by full name, including explicit _root_ declarations."""
    text = path.read_text()
    while "/-" in text:
        text, n = re.subn(r"/-(?:(?!/-).)*?-/", "", text, flags=re.S)
        if not n:
            raise ValueError(path)
    text = re.sub(r"--.*", "", text)
    blocks = {}
    ns = []
    for chunk in re.split(r"\n(?=(?!termination_by\b)\S)", text):
        top = chunk.partition("\n")[0].split()
        if not top:
            continue
        if top[0] == "namespace":
            ns.append(top[1])
        elif top[0] == "section" or top[:2] == ["noncomputable", "section"]:
            ns.append("")
        elif top[0] == "end" and ns:
            ns.pop()
        elif top[0] in ("theorem", "def"):
            name = top[1]
            if name.startswith("_root_."):
                name = name.removeprefix("_root_.")
            else:
                name = ".".join(s for s in [*ns, name] if s)
            if name in blocks:
                raise ValueError(name)
            blocks[name] = chunk
    return blocks


def implemented(row):
    mod = Path(row["module"].replace(".", "/"))
    port = Path("Silmaril", TOPIC, mod).with_suffix(".lean")
    name = row["target"]
    hdr = blocks(port)[name]
    proofs = Path("Silmaril/Proofs", TOPIC, mod.parent).with_suffix(".lean")
    scope, _, label = name.rpartition(".")
    key = scope + ".proof_" + label
    return blocks(proofs).get(key, hdr) if proofs.is_file() else hdr


def normalize(text):
    text = re.sub(r"\s+", " ", text)
    text = text.replace("dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]", "lg_simp")
    text = re.sub(r"\bproof_", "", text)
    text = re.sub(r"\b(?:SSA\.)?(?:Designated|V[a-f0-9]{8}|Specified|TotalMode|PoolOrders)\.", "", text)
    text = re.sub(r"\b(?:SSA\.)?(?:(?:Ref|SC|Std)\.)+", "", text)
    text = re.sub(r"\b(\w+)(?:D16|9BA)\b", r"\1", text)
    text = text.replace("(by decide)", "ok")
    # Historical theorem spellings and explicit field applications.
    for src, dst in {
        "RunOrder.ceqReg_": "ceqReg_",
        "PoolEqAtS.out_eq": "PoolEqAt.out_eq",
        "PoolEqAtS.unit_iff": "PoolEqAt.unit_iff",
        "CEqReg.unit_iffS": "CEqReg.unit_iff",
        "le_newlock_poolR_not_teq": "le_newlock_pool_not_teq",
        "PoolEqAt.poolEqAtS hp": "hp.poolEqAtS",
        "PoolLeAt.poolLeAtS hp": "hp.poolLeAtS",
        "(PoolEqAt.poolEqAtS h3)": "h3.poolEqAtS",
        "ht.poolEqAtS": "ht.poolEqAt",
        "CJudg.SemIn.validT (ihT j hj)": "(ihT j hj).validT",
        "LTyR.LocksetFree L": "L.LocksetFree",
        "Specs.FlipEmp.lift flipEmp": "flipEmp.lift",
        "unfold lockE; rw [": "rw [lockE, ",
    }.items():
        text = text.replace(src, dst)
    text = re.sub(r"Safety\.Moded\.ToRuns\.(\w+) (\(scRunsSafety_toRuns .*?hSg\))", r"\2.\1", text)
    text = re.sub(r"\((\(scRunsSafety_toRuns [^\n]*?hSg\)\.toRunsPart)\)", r"\1", text)
    # Explicit rewrites prevent duplicate generated equations and congruence lemmas.
    for terms in ("star_comm, star_comm (heldA ..), star_assoc",
                  "star_comm, star_comm (heldA ..)", "star_assoc, star_comm"):
        text = text.replace("rw [" + terms + "] rfl))", "ac_rfl))")
    text = re.sub(r"(star_emp|free_preAt|write_preAt|wk_emp)\]; rfl\)", r"\1])", text)
    text = re.sub(r"lg_simp rfl$", "lg_simp", text)
    return text


def compare(row, old, source, aliases=()):
    module = row["module"].rsplit(".", 1)[0].replace(".", "/")
    source_file = source / "SSA/SC" / (module + ".lean")
    original = blocks(source_file)[row["name"]]
    target = old[row["name"][:-4]] if row["depends"] == "alias" else row
    expected = normalize(body(original))
    actual = normalize(body(implemented(target)))
    for name in aliases:
        expected = expected.replace(name, name[:-4])
    if expected != actual:
        raise ValueError((row["name"], expected, actual))
