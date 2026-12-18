"""Bound the shared exporter's operator renaming to saturated finite-set unions."""

from functools import cache
import json
from pathlib import Path
from tempfile import TemporaryDirectory


def check_record(data):
    """Account for each renamed operator and instance together, including their universes."""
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
                case ["const", "Max.max", levels]:
                    if len(args) != 4:
                        raise ValueError("Expected a fully applied finite-set union")
                    right, left, inst, typ = args
                    match inst:
                        case ["app", ["app", ["const", "Finset.instMax", us], a], dec]:
                            if us != levels or typ != ["app", ["const", "Finset", levels], a]:
                                raise ValueError("Finite-set union type or universe mismatch")
                        case _:
                            raise ValueError("Wrong finite-set union instance")
                    count += 1
                    todo.extend([a, dec, left, right])
                case ["const", "Min.min" | "Finset.instMin" | "Finset.instMax", _]:
                    raise ValueError("Unexpected operator or unpaired instance")
                case _:
                    todo.extend(expr)
                    todo.extend(args)
    return count


@cache
def check_operator(project, source, run):
    """Check the explicitly named operation, independently of notation and instance search."""
    op = "Union.union" if source else "Max.max"
    inst = "instUnion" if source else "instMax"
    term = f"@{op} (Finset α) (@Finset.{inst} α d) s t"
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "UnionCheck.lean"
        src.write_text(f"""module
import Mathlib.Data.Finset.Lattice.Basic
universe u
example {{α : Type u}} (d : DecidableEq α) (s t : Finset α) :
    ({term}).val = @Multiset.ndunion α d s.val t.val := rfl
example {{α : Type u}} [d : DecidableEq α] (s t : Finset α) (a : α) :
    a ∈ {term} ↔ a ∈ s ∨ a ∈ t := Finset.mem_union
""")
        run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
            "-R", tmp, src, cwd=project)
