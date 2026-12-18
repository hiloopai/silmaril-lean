"""Check the finite-set operations before identifying their two compiler spellings."""

from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

SOURCE = ("Union.union", "Finset.instUnion")
PUBLIC = ("Max.max", "Finset.instMax")
NAMES = {*SOURCE, *PUBLIC, "Inter.inter", "Finset.instInter", "Min.min", "Finset.instMin"}


def raw_driver(path):
    """Keep the shared SSA exporter but disable its four unconditional rewrites locally."""
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != "aad49fafde5acc33dcc82aacd1457f59740389df8a44eebf8ccba8bab8b48cad":
        raise ValueError("Changed shared forward exporter")
    code = raw.decode()
    for before, after in [*zip(SOURCE, PUBLIC), ("Inter.inter", "Min.min"),
                          ("Finset.instInter", "Finset.instMin")]:
        rule = f"  if n == `{before} then return `{after}\n"
        if code.count(rule) != 1:
            raise ValueError("Missing operator rule for " + before)
        code = code.replace(rule, "")
    return code


def normalize(data, source, expected):
    """The only accepted operator is an application to its matching finite-set instance."""
    op, instance = SOURCE if source else PUBLIC
    count = 0
    for line in data.splitlines():
        todo = [json.loads(line)]
        while todo:
            expr = todo.pop()
            if not isinstance(expr, list):
                continue
            args = []
            while expr and expr[0] == "app":
                args.append(expr[2])
                expr = expr[1]
            match expr:
                case ["const", name, levels] if name == op:
                    if len(args) != 4:
                        raise ValueError("Expected a fully applied finite-set union")
                    right, left, inst, typ = args
                    match inst:
                        case ["app", ["app", ["const", key, us], a], dec] if key == instance:
                            if us != levels or typ != ["app", ["const", "Finset", levels], a]:
                                raise ValueError("Finite-set union type or universe mismatch")
                        case _:
                            raise ValueError("Wrong finite-set union instance")
                    count += 1
                    todo.extend([a, dec, left, right])
                case ["const", name, _] if name in NAMES:
                    raise ValueError("Unexpected operator or unpaired instance: " + name)
                case _:
                    todo.extend(expr)
                    todo.extend(args)
    if count != expected:
        raise ValueError("Different number of finite-set unions")
    # Pin the two raw counts independently. Preserve every other byte in the export.
    for before, after in zip((op, instance), PUBLIC):
        token = f'["const","{before}",'.encode()
        if data.count(token) != count:
            raise ValueError("Unaccounted finite-set constant: " + before)
        if source:
            data = data.replace(token, f'["const","{after}",'.encode())
    return data


@cache
def check_operator(project, source, run):
    """Kernel-check the whole function at an arbitrary type and explicit equality decision."""
    op, inst = SOURCE if source else PUBLIC
    term = f"@{op} (Finset α) (@{inst} α d)"
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "UnionCheck.lean"
        src.write_text(f"""module
import Mathlib.Data.Finset.Lattice.Basic

universe u

private theorem unionIdentity {{α : Type u}} (d : DecidableEq α) :
    {term} =
      fun (s t : Finset α) => @Finset.mk α (@Multiset.ndunion α d s.val t.val)
        (@Multiset.Nodup.ndunion α d s.val t.val t.nodup) := rfl

private theorem unionMembership {{α : Type u}} [d : DecidableEq α] (s t : Finset α) (a : α) :
    a ∈ {term} s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

#print axioms unionIdentity
#print axioms unionMembership
""")
        out = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                  "-R", tmp, src, cwd=project)
        for name in ("unionIdentity", "unionMembership"):
            line = f"'_private.UnionCheck.0.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in " ".join(out.decode().split()):
                raise ValueError("Unexpected axiom report for " + name)
