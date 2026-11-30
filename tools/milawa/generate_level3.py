#!/usr/bin/env python3
"""Compile the pinned fixed-shape Level 3 defderiv schemas to checked recipe data."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

# The grammar below reads the named source books and compiles a closed subset of
# the defderiv DSL. A changed source, unsupported expression or unresolved call
# is an error. The Lean checker validates every emitted step independently.
BOOKS = {
    "ACL2/levels/level3.lisp": "1674b1f8e708b763a506c29ae9d2d22c165fdfb2b6083addca0aa6e278a0d865",
    "ACL2/build/pequal.lisp": "20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2",
    "ACL2/build/equal.lisp": "8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1",
    "ACL2/build/iff.lisp": "53f9f2fb744ec904b9c59c51a28181646025cf59602aba0b8a5514827bc307c2",
    "ACL2/build/if.lisp": "950bdf9cfe11a367cba9240f3245f2f2838d51e5f99c3208a88cba0b43b5779f",
    "ACL2/build/not.lisp": "d14b17aea15aab366b76f7aa5a490a068d8cac77909e48b4626e471e324d300e",
    "ACL2/clauses/disjoined-update-clause-bldr.lisp": "2e9067332d215107dafdfb1abb4065be0801bdd0cb3b7f0f2b95c7664c981de5",
}
TOKEN = re.compile(r';[^\n]*|"(?:[^"\\]|\\.)*"|[()\']|[^\s()\';"]+')
VARIADIC = {
    "BUILD.MODUS-PONENS-LIST", "BUILD.DISJOINED-MODUS-PONENS-LIST",
    "BUILD.GENERIC-SUBSET", "BUILD.MULTI-ASSOC-EXPANSION",
}
BASIS = {
    "BUILD.AXIOM", "BUILD.THEOREM", "BUILD.INSTANTIATION", "BUILD.EXPANSION",
    "BUILD.ASSOCIATIVITY", "BUILD.CUT", "BUILD.CONTRACTION", "BUILD.BASE-EVAL",
    "BUILD.PROPOSITIONAL-SCHEMA", "BUILD.FUNCTIONAL-EQUALITY",
}
# Source documentation annotates the last line of this proof with !=.
# Its actual modus-ponens call proves the declared = conclusion.
FINAL_ANNOTATION = {"BUILD.DISJOINED-TRANSITIVITY-OF-IFF"}


def forms(source):
    scopes = [[]]
    prefix = 0
    for token in TOKEN.findall(source):
        if token.startswith(";"):
            continue
        if token == "'":
            prefix += 1
            continue
        if token == ")":
            if len(scopes) == 1 or prefix:
                raise ValueError("unbalanced source expression")
            scopes.pop()
            continue
        raw = [] if token == "(" else token.upper()
        expr = raw
        for _ in range(prefix):
            expr = ["QUOTE", expr]
        scopes[-1].append(expr)
        prefix = 0
        if token == "(":
            scopes.append(raw)
    if len(scopes) != 1 or prefix:
        raise ValueError("incomplete source expression")
    return scopes[0]


def quoted(value):
    return json.dumps(value, ensure_ascii=True)


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def term(expr):
    match expr:
        case ["?", name]:
            return f'(.hole {quoted(name)})'
        case str(name) if name in {"NIL", "T"}:
            return f'(.literal (.quote (.symbol {quoted(name)})))'
        case str(name):
            return f'(.literal (.var {quoted(name)}))'
        case ["QUOTE", str(name)]:
            return f'(.literal (.quote (.symbol {quoted(name)})))'
        case [str(name), *args]:
            return f'(.call {quoted(name)} {lean_list(map(term, args))})'
        case _:
            raise ValueError(f"unsupported term pattern {expr!r}")


def formula(expr):
    match expr:
        case ["=", lhs, rhs]:
            return f"(.equal {term(lhs)} {term(rhs)})"
        case ["!=", lhs, rhs]:
            return f"(.neg {formula(['=', lhs, rhs])})"
        case ["!", arg]:
            return f"(.neg {formula(arg)})"
        case ["V", lhs, rhs]:
            return f"(.or {formula(lhs)} {formula(rhs)})"
        case str(name):
            return f'(.hole {quoted(name)})'
        case _:
            raise ValueError(f"unsupported formula pattern {expr!r}")


def guard(expr):
    match expr:
        case ["LOGIC.CONSTANTP", ["@TERM", value]]:
            return f"(.constant {term(value)})"
        case ["IFF", ["LOGIC.UNQUOTE", ["@TERM", value]], "T"]:
            return f"(.nonNilConstant {term(value)})"
        case ["NOT", ["EQUAL", ["@TERM", left], ["@TERM", right]]]:
            return f"(.distinct {term(left)} {term(right)})"
        case _:
            raise ValueError(f"unsupported guard {expr!r}")


def compile_recipe(name, definition, initial, premise_patterns):
    proof = definition[":PROOF"]
    if proof[0] == "COND" and proof[-1][0] == "T" and len(proof[-1]) == 2:
        # The generic branch derives the result even when a shortcut applies.
        proof = proof[-1][1]
    if proof[0] != "@DERIVE":
        raise ValueError(f"{name}: unsupported proof body {proof[0]!r}")
    bindings = dict(initial)
    dependencies = set()
    output = []

    def ref(key):
        if key.startswith("@") and key[1:] and set(key[1:]) == {"-"}:
            index = len(initial) + len(output) - len(key[1:])
            if index >= len(initial):
                return index
        if key in bindings:
            return bindings[key]
        raise ValueError(f"{name}: unresolved proof reference {key}")

    for index, (claim, operation, *labels) in enumerate(proof[1:]):
        method, *args = operation
        if method in {"@GIVEN", "LOGIC.APPEAL-IDENTITY"}:
            [value] = args
            action = f".reuse {ref(value)}"
            # @given returns the actual proof argument. Its source annotation
            # is explanatory, so take the claim from the matched premise.
            if value in premise_patterns:
                claim = premise_patterns[value]
        else:
            operands = []
            sigma = "none"
            for arg in args:
                match arg:
                    case str(reference):
                        operands.append(str(ref(reference)))
                    case ["@TERM" | "@FORMULA", _]:
                        # The written conclusion already instantiates this operand.
                        pass
                    case ["@SIGMA", *pairs]:
                        entries = []
                        for key, dot, value in pairs:
                            if dot != ".":
                                raise ValueError(f"{name}: expected dotted substitution pair")
                            entries.append(f"({quoted(key)}, {term(value)})")
                        sigma = f"(some {lean_list(entries)})"
                    case [str(provider)] if method in {"BUILD.THEOREM", "BUILD.AXIOM"}:
                        # Checking the emitted leaf checks the exact formula's membership.
                        if not re.fullmatch(r"[A-Z][A-Z0-9.-]*", provider):
                            raise ValueError(f"{name}: unknown premise provider {provider}")
                    case _:
                        raise ValueError(f"{name}: unsupported proof operand {arg!r}")
            action = f".step {quoted(method)} {lean_list(operands)} {sigma}"
            dependencies.add(method)
        if name in FINAL_ANNOTATION and index == len(proof) - 2:
            claim = definition[":DERIVE"]
        output.append(f"      ⟨{formula(claim)}, {action}⟩")
        for label in labels:
            if label in bindings:
                raise ValueError(f"{name}: repeated line label {label}")
            bindings[label] = len(initial) + index
    return ",\n".join(output), dependencies


def compile_schema(name, definition):
    sources = definition.get(":FROM", [])
    premises, terms, formulas = [], [], []
    refs, premise_patterns = {}, {}
    for kind, variable, pattern in sources:
        if kind == "PROOF":
            refs[variable] = len(premises)
            premise_patterns[variable] = pattern
            premises.append(formula(pattern))
        elif kind == "TERM":
            terms.append(term(pattern))
        elif kind == "FORMULA":
            formulas.append(formula(pattern))
        else:
            raise ValueError(f"{name}: unsupported input type {kind}")
    recipe, deps = compile_recipe(name, definition, refs, premise_patterns)
    result = formula(definition[":DERIVE"])
    guards = lean_list(map(guard, definition.get(":WHERE", [])))
    result = f"""  ⟨{quoted(name)}, {result},
    {lean_list(premises)}, {lean_list(terms)}, {lean_list(formulas)}, {guards},
    [
{recipe}
    ]⟩"""
    return result, deps


def indexed_books(milawa, books=BOOKS):
    for path, digest in books.items():
        data = (milawa / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"{path}: source SHA-256 differs")
        yield forms(data.decode("ascii"))


def source(milawa, books=BOOKS, level="LEVEL3"):
    definitions = {}
    for book in indexed_books(milawa, books):
        for form in book:
            if isinstance(form, list) and form[:1] == ["DEFDERIV"]:
                name = form[1]
                if name in definitions:
                    raise ValueError(f"duplicate source rule {name}")
                definitions[name] = dict(zip(form[2::2], form[3::2], strict=True))
            if isinstance(form, list) and form[:2] == ["DEFUND", level + ".STEP-OKP"]:
                clauses = form[-1][-1][1:]
                dispatcher = [test[2][1] for test, _ in clauses[:-1]]
    return definitions, dispatcher


def emit(milawa):
    definitions, dispatcher = source(milawa)
    repo = Path(__file__).resolve().parents[2]
    level2 = (repo / "opt-in/milawa/Silmaril/Logic/Milawa/Level2/Rules/Defs.lean").read_text()
    basis = BASIS | set(re.findall(r'⟨"([^"]+)"', level2))
    entries = {}
    visiting = set()

    def add(name):
        if name in entries or name in basis:
            return
        if name in visiting:
            raise ValueError(f"recursive fixed-shape recipe call to {name}")
        visiting.add(name)
        schema, dependencies = compile_schema(name, definitions[name])
        for dependency in sorted(dependencies):
            add(dependency)
        entries[name] = schema
        visiting.remove(name)

    for name in dispatcher:
        if name not in VARIADIC:
            add(name)
    catalog = ",\n".join(entries.values())
    return f"""module

public import Silmaril.Logic.Milawa.Level3.Schema.Defs

/-!
Fixed-shape recipes compiled from pinned defderiv source by
`tools/milawa/generate_level3.py`. The DAG checker validates the resulting steps.
-/

public section

namespace Silmaril.Milawa.Level3

def generatedSchemas : List Schema :=
 [
{catalog}
 ]

end Silmaril.Milawa.Level3
"""


def fixture_patterns(milawa):
    definitions, dispatcher = source(milawa)
    return schema_fixtures(definitions, [name for name in dispatcher if name not in VARIADIC])


def schema_fixtures(definitions, dispatcher):
    """Invent one positive instance and a repeated-variable mutation per schema."""

    def render(value):
        if isinstance(value, list):
            return "(" + " ".join(map(render, value)) + ")"
        return value

    groups = []
    for name in dispatcher:
        definition = definitions[name]
        inputs = definition.get(":FROM", [])
        claims = [definition[":DERIVE"], *(p for kind, _, p in inputs if kind == "PROOF")]
        explicit = {item[1] for kind, _, item in inputs
                    if kind == "TERM" and item[:1] == ["?"]}
        occurrences = {}

        def t(expr, mutation):
            match expr:
                case ["?", var]:
                    occurrences[var] = occurrences.get(var, 0) + 1
                    if mutation == [var]:
                        mutation.clear()
                        return "FIXTURE-WRONG"
                    if name == "EVAL-LEMMA-1-BLDR" and var == "A2":
                        return ["QUOTE", "T"]
                    if name == "BUILD.NOT-PEQUAL-CONSTANTS":
                        return ["QUOTE", f"TERM-{var}"]
                    if var in explicit:
                        return ["FIXTURE-F", f"TERM-{var}"]
                    return f"TERM-{var}"
                case str(var) if var in {"NIL", "T"}:
                    return ["QUOTE", var]
                case str(var):
                    return var
                case ["QUOTE", _]:
                    return expr
                case [head, *args]:
                    return [head, *(t(arg, mutation) for arg in args)]
                case _:
                    raise ValueError(f"{name}: unsupported fixture term")

        def f(expr, mutation):
            match expr:
                case ["=" | "!=", left, right]:
                    result = ["PEQUAL*", t(left, mutation), t(right, mutation)]
                    return ["PNOT*", result] if expr[0] == "!=" else result
                case ["!", inner]:
                    return ["PNOT*", f(inner, mutation)]
                case ["V", left, right]:
                    return ["POR*", f(left, mutation), f(right, mutation)]
                case str(var):
                    return ["PEQUAL*", f"FORMULA-{var}", f"FORMULA-{var}"]
                case _:
                    raise ValueError(f"{name}: unsupported fixture formula")

        result, *premises = [f(claim, []) for claim in claims]
        repeated = next((v for v, count in occurrences.items() if count > 1), None)
        if repeated is None:
            altered = "NIL"
        else:
            mutation = [repeated]
            altered = [f(claim, mutation) for claim in claims]
        groups.append(render([name, result, premises, altered, "T" if explicit else "NIL"]))
    return "\n".join(groups) + "\n"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("milawa", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        args.output.write_text(emit(args.milawa), encoding="utf-8")
    except (KeyError, OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
