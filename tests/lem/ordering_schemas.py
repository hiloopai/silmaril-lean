"""Inspect the stored polymorphic Either laws and independently proved scope controls."""

from pathlib import Path

ROOT = Path(__file__).parent / "library" / "structural"


def controls(isa):
    all_, arrow, colon, left = (r"\<forall>", r"\<Rightarrow>", "::", "Inl") if isa else ("!", "->", ":", "INL")
    op = "Lem_either.either_setElemCompare" if isa else "lem_either$either_setElemCompare"
    f = f"(f {colon} 'a {arrow} 'b {arrow} ordering)"
    g = f"(g {colon} 'c {arrow} 'd {arrow} ordering)"
    if not isa:
        for name, i, j, rhs in [("ll", "INL", "INL", "f x y"), ("rr", "INR", "INR", "g x y"),
                                ("lr", "INL", "INR", "LESS"), ("rl", "INR", "INL", "GREATER")]:
            yield name, f"!{f} {g} x y. {op} f g ({i} x) ({j} y) = {rhs}"
    collapsed = g.replace("'c", "'a").replace("'d", "'b")
    xs = f"(x {colon} 'a) (z {colon} 'a) y"
    for name, second, binders, args, x in [
        ("swapped", g, "x y", "g f", "x"),
        ("collapsed", collapsed, "x y", "f g", "x"),
        ("scope", g, "y x", "f g", "x"),
        ("outer", g, xs, "f g", "x"),
        ("inner", g, xs, "f g", "z"),
    ]:
        yield name, f"{all_}{f} {second} {binders}. {op} {args} ({left} {x}) ({left} y) = {args[0]} {x} y"


def hol_script():
    goals = ",\n".join(f"``{eq}``" for _, eq in controls(False))
    return (ROOT / "OrderingSchemas.sml").read_text().replace("CONTROLS", goals)


def isa_script():
    statements = [f'lemma {name}: "{eq}" by simp' for name, eq in controls(True)]
    return "\n".join(statements) + "\n" + (ROOT / "OrderingSchemas.thy").read_text()


def read(out):
    return [line.split() for line in (out / "polymorphic").read_text().splitlines()]
