"""Reflect the pinned infix productions and exercise their interactions before typechecking."""

from itertools import product
import json
import os
import re
import tempfile

# One spelling of each terminal in rules 129–180. The trace below checks
# their classes, including symbols whose first two characters are reserved.
OPERATORS = ["**", "*", "/", "+", "-", "::", "@", "^", "=", "<", ">=", ">=+",
             "IN", "MEM", "&&", "||", "-->"]
EXTRA = ["lsl", "lsr", "asr", "mod", "div", "land", "lor", "lxor", "union", "inter",
         "NIN", "subset", "\\", "&&&", "|||", "==", "<--", "-->>", "==>+", "***", "*+", "%", "@@"]


def read_rules(output):
    """Read the numbered grammar (not the later dump of LR states)."""
    rules = []
    for line in output.splitlines():
        words = line.split()
        if not words or not words[0].isdigit() or not 129 <= int(words[0]) <= 180:
            continue
        if int(words[0]) != 129 + len(rules):
            raise SystemExit("missing or repeated infix production")
        if words[1] == "|" and rules:
            lhs, rhs = rules[-1][0], words[2:]
        elif words[2] == ":":
            lhs, rhs = words[1], words[3:]
        else:
            raise SystemExit(f"unknown production syntax {line}")
        rules.append((lhs, rhs))
    if len(rules) != 52:
        raise SystemExit("incomplete infix grammar")
    return rules


def reflect(lhs, rhs):
    """Reject any shape not faithfully representable by Precedence.Production."""
    levels = {"app_exp": (10, "false"), "right_atomic_exp": (10, "true")}
    for p, tier in enumerate("imp or and eq at cons plus star starstar".split(), 1):
        levels[tier + "_exp"] = p, "false"
        levels[tier + "_right_atomic_exp"] = p, "true"
    if lhs == "exp" and len(rhs) == 1 and levels[rhs[0]][0] == 1:
        return f".exp {levels[rhs[0]][1]}"
    p, ext = levels[lhs]
    if len(rhs) == 1 and levels[rhs[0]] == (p + 1, ext):
        return f".pass {p} {ext}"
    if len(rhs) == 3:
        a, left = levels[rhs[0]]
        b, right = levels[rhs[2]]
        if left == "false" and right == ext and re.fullmatch("[A-Z][a-zA-Z]*", rhs[1]):
            return f".bin {p} {ext} {a} .{rhs[1]} {b}"
    raise SystemExit(f"unrepresentable infix rule {lhs} -> {rhs}")


def check_actions(src, rules):
    """Check the three constructor templates that the typed grammar interprets."""
    text = (src / "src/parser.mly").read_text(encoding="utf-8")
    section = text[text.index("\nstarstar_exp:"):text.index("\ncomma_exps:")]
    actions = re.findall(r"\| ([^{}]+?)\{([^{}]+)\}", section)
    for (lhs, rhs), (symbols, action) in zip(rules, actions, strict=True):
        if len(rhs) == 1:
            template = "$1"
        elif rhs[1] == "ColonColon":
            template = "eloc(Cons($1,fst$2,$3))"
        else:
            template = "eloc(Infix($1,SymX_l($2,locn 2 2),$3))"
        if rhs != symbols.split() or re.findall(r"\w+|\S", action) != re.findall(r"\w+|\S", template):
            raise SystemExit(f"unexpected semantic action in {lhs} -> {rhs}")


def infix_table(run, work, src):
    run("ocamlyacc", "-v", "-b", work / "grammar", src / "src/parser.mly")
    output = (work / "grammar.output").read_text()
    rules = read_rules(output)
    check_actions(src, rules)
    # Check the actual shift/reduce decisions exercised by declaration_cases.
    conflicts = re.findall(r"conflict \((.*?)\) on (\w+)", output)
    decisions = [(re.sub(r"shift \d+", "shift", choice), token) for choice, token in conflicts]
    if sorted(decisions) != sorted([("shift, reduce 223", "Rsquare"), ("shift, reduce 286", "Let_"),
                                    ("reduce 22, reduce 25", "Semi"), ("reduce 23, reduce 41", "Semi")]):
        raise SystemExit("the four ocamlyacc conflicts have changed")

    path = work / "operators.lem"
    ops = OPERATORS + EXTRA
    path.write_text("\n".join(f"let f = x {op} y" for op in ops))
    with tempfile.TemporaryFile() as trace:
        run(src / "src/reference.native", path, env=dict(os.environ, OCAMLRUNPARAM="p"), stderr=trace)
        trace.seek(0)
        tokens = re.findall(r"read token (\w+)", trace.read().decode())
    if len(tokens) != 6 * len(ops) + 1 or tokens[-1] != "Eof":
        raise SystemExit("incomplete infix token trace")
    tags = {}
    for i, op in enumerate(ops):
        chunk = tokens[6*i:6*i+6]
        if chunk[:4] != ["Let_", "X", "Eq", "X"] or chunk[5] != "X":
            raise SystemExit(f"unexpected tokens around {op}")
        tags[op] = chunk[4]
    terminals = {rhs[1] for _, rhs in rules if len(rhs) == 3}
    if {tags[x] for x in OPERATORS} != terminals or set(tags.values()) != terminals:
        raise SystemExit("uncovered infix terminal")

    rows = ",\n  ".join(reflect(lhs, rhs) for lhs, rhs in rules)
    checked = work / "Extracted.lean"
    checked.write_text(f"""module
import Silmaril.Logic.Lem.Surface.Parser.Precedence.Thms

open Silmaril.Logic.Lem.Surface Parser Precedence
def extracted : List Production := [
  {rows}]
theorem agrees : extracted = productions := by decide +kernel
example {{ts i x j}} (h : ExprEnd ts j) : Reads expr ts i x j ↔ Expression extracted ts i x j := by
  rw [agrees]; exact reads_iff h
""" + "".join(f"example : terminal? {json.dumps(op)} = some .{t} := by decide +kernel\n" for op, t in tags.items()))
    run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", checked)
    print(f"Infix grammar: {len(rules)} kernel-checked productions, {len(tags)} traced spellings")
    return rules, tags


def ident(name):
    return {"ident": {"id": [name]}}


def tree(rules, tags, a, b, extending):
    """Try both parenthesizations using only the reference nonterminals.
    Unit productions are printed tightest first, so one pass closes each interval.
    """
    ops = [a, b]
    leaves = [{"app_exp": ident(x)} for x in "xyz"]
    if extending:
        leaves[2] = {"right_atomic_exp": {"ite": dict(cond=ident("c"), yes=ident("p"), no=ident("q"))}}
    chart = {}
    for width in range(1, 4):
        for i in range(4 - width):
            j = i + width
            results = chart[i, j] = leaves[i].copy() if width == 1 else {}
            for lhs, rhs in rules:
                if len(rhs) == 1 and rhs[0] in results:
                    if lhs in results:
                        raise SystemExit(f"ambiguous unit production for {ops}")
                    results[lhs] = results[rhs[0]]
                if len(rhs) != 3:
                    continue
                for k in range(i+1, j):
                    op = ops[k-1]
                    x = chart[i, k].get(rhs[0])
                    y = chart[k, j].get(rhs[2])
                    if x is None or y is None or tags[op] != rhs[1]:
                        continue
                    if lhs in results:
                        raise SystemExit(f"ambiguous binary production for {ops}")
                    results[lhs] = ({"cons": dict(head=x, tail=y)} if op == "::" else
                                    {"binop": dict(left=x, op=op, right=y)})
    return chart[0, 3].get("exp")


def precedence_cases(rules, tags):
    for a, b, extending in product(OPERATORS, OPERATORS, (False, True)):
        last = "if c then p else q" if extending else "z"
        expr = tree(rules, tags, a, b, extending)
        claim = {"claim": dict(kind="assertion", targets="all", name="t", body=expr)}
        yield f"assert t : x {a} y {b} {last}", [claim] if expr else False


def declaration_cases():
    # A constructor-by-constructor expectation catches even symmetric
    # omissions in the two projections. Preserve repeated targets and order.
    selections = [("", "all"), ("non_exec", "nonExec"), ("{}", {"only": {"ts": []}}),
                  ("~{hol;coq;hol}", {"except": {"ts": ["hol", "coq", "hol"]}})]
    for t in "hol isabelle ocaml coq tex html lem".split():
        selections.append(("{" + t + "}", {"only": {"ts": [t]}}))
    for spelling, ts in selections:
        source = f"""module A = struct module B = struct
class inline (C ''n) val {spelling} (MEM) [`mem`] : t ''n val {{}} g : bool end (*λ*);;
declare isabelle target_rep field M.x y = y;;
end;; module N = B end"""
        n = {"length": {"n": {"var": {"name": "n"}}}}
        methods = [dict(targets=ts, name="MEM", ascii="mem", ty={"app": dict(ctor=["t"], args=[n])}),
                   dict(targets={"only": {"ts": []}}, name="g", ascii=None, ty={"app": dict(ctor=["bool"], args=[])})]
        cls = {"classDef": dict(isInline=True, name="C", param={"length": {"name": "n"}}, methods=methods)}
        rep = dict(target="isabelle", kind="field", id=["M", "x"], params=["y"], rhs={"replacement": {"expr": ident("y")}})
        inner = {"moduleDef": dict(name="B", defs=[cls, {"directive": {"decl": {"termRep": rep}}}])}
        alias = {"moduleAlias": dict(name="N", path=["B"])}
        yield source, [{"moduleDef": dict(name="A", defs=[inner, alias])}]

    for selector in ["~{}", "{hol;}", "{hol,isabelle}", "{HOL}", "{non_exec}"]:
        yield f"class (C 'a) val {selector} x : t end", False
    for param in ["'a", "''n"]:
        # With a semicolon, the unparenthesized variable reduces to
        # tnvar. A range and => must follow. A closing ] or parentheses
        # around the application instead permits an unconstrained scheme.
        for body, ok in [(f"T {param}; 1=1 => bool;", True), (f"T {param};", False),
                         (f"(T {param});", True), (f"T {param}", True)]:
            yield f"indreln [r : forall {param}. {body}] l : forall . true ==> r", ok
    for tail, ok in [("", True), ("let x = y in x", True), (";; let x = y", True), ("let x = y", False)]:
        yield f"module A = struct declare hol target_rep field f = {tail} end", ok
    for body, ok in [
        ("module B = struct type t;; end;;", True), ("module B = struct ;; end", False),
        ("module B = struct type t;;;; end", False), ("module b = A", False),
        ("val x : forall 'a. 'a", True), ("val {hol} x : t", False),
        ("class (C 'a) val x : forall 'b. 'b end", False),
        ("class (C 'a) val x : t;; end", False), ("class (C 'a) end", False),
        ("instance (C t) let {hol} x = y let ~{hol} x = z end", True),
        ("instance (C t) let x = y;; end", False),
        ("declare {hol} ascii_rep field M.x = `x`", True),
        ("declare hol ascii_rep field M.x = `x`", False),
        ("declare {hol} target_rep field M.x = y", False),
        ("let x = <| a @ b with f = x |>", True), ("let x = <| a = b with f = x |>", False),
        ("let x = a >= (fun b -> b)", True), ("let x = a >= fun b -> b", False),
    ]:
        yield f"module A = struct {body} end", ok


def check_conflicts(run, work, exe, paths):
    """Witness each winning action with the indicated lookahead in a successful parse."""
    output = (work / "grammar.output").read_text()
    states = re.findall(r"(\d+): (?:shift|reduce)/reduce conflict \((shift|reduce) (\d+), reduce \d+\) on (\w+)", output)
    if len(states) != 4:
        raise SystemExit("missing conflict states")
    with tempfile.TemporaryFile() as trace:
        run(exe, *paths, env=dict(os.environ, OCAMLRUNPARAM="p"), stderr=trace)
        trace.seek(0)
        data = trace.read().decode()
    for state, action, dest, token in states:
        step = "shift to state" if action == "shift" else "reduce by rule"
        if f"State {state}: read token {token}(_)\nState {state}: {step} {dest}\n" not in data:
            raise SystemExit(f"missing conflict decision for {token} in state {state}")
    print(f"Declaration conflicts: {len(states)} winning actions traced")


def probes(run, work, src):
    rules, tags = infix_table(run, work, src)
    expected = {}
    for group, cases in [("infix", precedence_cases(rules, tags)), ("decl", declaration_cases())]:
        for i, (source, result) in enumerate(cases):
            path = work / f"{group}-{i}.lem"
            path.write_text(source, encoding="utf-8")
            expected[path] = result
    return expected


def verify(run, work, compare, exe, expected, results):
    for group in ("infix", "decl"):
        paths = [p for p in expected if p.name.startswith(group + "-")]
        rows = run(exe, *paths).splitlines()
        for p, row in zip(paths, rows, strict=True):
            want, got, ref = expected[p], results[p], json.loads(row)
            if got != ref or (ref is not None) != bool(want) or (isinstance(want, list) and ref != want):
                raise SystemExit(f"{group} probe disagrees with reference or expected tree: {p.read_text()}")
        good = [p for p in paths if expected[p]]
        print(f"{group} interactions: {len(good)} ASTs, {len(paths)-len(good)} rejections")
        if group == "decl":
            check_conflicts(run, work, exe, good)

    # Include every original source and local sample, with both outcomes.
    paths = list(results)
    ours = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", compare, "--sites", *paths).splitlines()
    theirs = run(exe, "--sites", *paths).splitlines()
    count = 0
    for path, left, right in zip(paths, ours, theirs, strict=True):
        a, b = json.loads(left), json.loads(right)
        if a != b or (a is None) != (results[path] is None):
            raise SystemExit(f"inconsistent declaration ranges or separators for {path}")
        count += a is not None
    print(f"Declaration sites: {count} matching forests, {len(paths)-count} rejections")
