"""Active and target-excluded clients of the complete pinned Basic_classes.lem."""

DEFAULTS = ("defaultCompare", "defaultLess", "defaultLessEq", "defaultGreater", "defaultGreaterEq")


def clients(src):
    """Use the unmodified library through LEMLIB. Count generated clients separately."""
    calls = {x: x + " true false" for x in DEFAULTS}
    calls["pairEqualBy"] = (
        "pairEqualBy unsafe_structural_equality unsafe_structural_equality (true, true) (true, false)"
    )
    bodies = {x: "let used = " + call for x, call in calls.items()}
    bodies["inactive"] = "\n".join(f"let {{ocaml}} off{i} = {call}" for i, call in enumerate(calls.values()))
    bodies["functions"] = "let same (f : bool -> bool) (g : bool -> bool) = unsafe_structural_equality f g"
    roots = {}
    (src / "availability").mkdir()
    for case, body in bodies.items():
        name = f"availability/{case.lower()}.lem"
        text = "open import Basic_classes\n" + body + "\n"
        (src / name).write_text(text, encoding="utf-8")
        roots[name] = dict(group="availability", case=case, source=text)
    return roots


def verify(row, target):
    case = row["case"]
    ref = row[target]["upstream"]
    if case in DEFAULTS:
        # Lem prints the environment before checking undefined symbols during emission.
        expected = f"constant 'Basic_classes.{case}' is explicitly declared undefined for target {target}"
        agreed = ref["phase"] == "checked" and not ref["emitted"] and expected in ref["message"]
    elif case == "pairEqualBy":
        expected = f"unbound variable for targets {{{target}}}: pairEqualBy"
        agreed = ref["phase"] == "type" and expected in ref["message"]
    else:
        agreed = ref["phase"] == "checked" and ref["emitted"]
    if not agreed:
        raise SystemExit(f"unexpected reference availability of {case} on {target}")
    # Dependency failures are recorded as such. They do not test rejection at the call site.
    if case in (*DEFAULTS, "pairEqualBy") and row[target]["standard"]["phase"] == "ok":
        raise SystemExit(f"standard linker exported unavailable Basic_classes.{case} on {target}")
