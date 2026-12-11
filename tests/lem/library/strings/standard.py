"""Run the five complete import closures and positive tests on unmodified source slices."""

import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOTS = ("string", "string_extra", "show", "show_extra", "transform")


def usable_migration(lines):
    """Both original blocks around line 213, which refers to unbound find_non_pure."""
    return lines[:212] + lines[213:]


def migration(lib, collections=False, full_list=False):
    """Use the same source blocks in the native and Standard replays."""
    lines = (lib / "transform.lem").read_bytes().splitlines(keepends=True)
    facade = ("declare {isabelle;hol;ocaml;coq} rename module = Lem_pervasives_extra\n"
              "include import List Maybe Num List_extra\n")
    clients = [("migration_client.lem", (HERE / "migration_client.lem").read_text())]
    if collections or full_list:
        facade += "include import Basic_classes Map Set Set_extra\n"
        # The refactoring replay uses the original six collection exports.
        # Extend only the in-memory file shared by the two string replays.
        iteration = """val legacy_lfp : forall 'a. SetType 'a => set 'a -> (set 'a -> set 'a) -> set 'a
let legacy_lfp s f = Transform.Set.lfp s f
"""
        clients.append(("collections_client.lem", (HERE / "collections_client.lem").read_text() + iteration))
    if full_list:
        facade += "include import Sorting Map_extra Set_helpers\n"
        block = usable_migration(lines)
    else:
        block = lines[:92]
        if collections:
            sites = (131, 132, 133, 138, 146, 147, 150, 151, 172, 174, 176, 177, 187, 188, 192)
            block += [lines[i - 1] for i in sites]
        block += lines[197:203] + [lines[208]]
        if collections:
            block.append(lines[227])
        block += [lines[i - 1] for i in (229, 257)]
    return [("pervasives_extra.lem", facade), ("transform.lem", b"".join(block).decode())] + clients


def fixtures(lib):
    def lines(name, *ranges):
        file = name + ".lem"
        raw = (lib / file).read_bytes().splitlines(keepends=True)
        if ranges:
            raw = [line for i, line in enumerate(raw, 1)
                   if any(i == r if isinstance(r, int) else r[0] <= i <= r[1] for r in ranges)]
        return file, b"".join(raw).decode()

    # The pinned files have only top-level imports of other source files.
    # Standard independently checks the dependencies and computes its schedule.
    def closure(root):
        todo = [root]
        files = []
        for name in todo:
            site = lines(name)
            files.append(site)
            imports = re.findall(r"^\s*(?:(?:open|include)\s+)?import +([A-Z][\w ]*)", site[1], re.M)
            for group in imports:
                for module in group.split():
                    if module.lower() not in todo:
                        todo.append(module.lower())
        return files

    for root in ROOTS:
        yield root, closure(root), [], None

    common = [lines("bool"), lines("basic_classes", 5, 86, (103, 107), (142, 148)),
              lines("list", (34, 40), (183, 196), (339, 349), (593, 602)), lines("maybe", (15, 17)),
              lines("num", (33, 35), (52, 54), 123, 137, 150, (233, 241), (292, 300),
                    (312, 317), (418, 426))]
    extra = [lines("assert_extra"), lines("tuple", 7), lines("list_extra", (16, 30), (39, 46))]
    strings = common + extra + [lines("string", (1, 31), (50, 54), (59, 63), (73, 78), (88, 92),
                                       (102, 107), (116, 128), (133, 134), (139, 151), (160, 171))]
    show = lines("show")
    compare = lines("string_extra", (1, 35), (119, 154))
    client = '''open import String String_extra Maybe Show
let opt = show (Just true)
let pair = show ("abc", false)
let joined = concat "," ["a";"b";"c"]
let flat = stringConcat ["ab";"c"]
let repeated = makeString 3 #'\\xFF'
let zeroBytes = makeString 0 #'\\xFF'
let restored = match "abc" with empty_string -> "" | cons_string c cs -> makeString 5 c ^ cs end
let boundary = concat "," ["a";"";"b"]
let high = show (toString [#'\\xFF'; #'\\x22'; #'\\x00'])
let displayNone = show ([] : list bool)
let displayMany = show [true;false;true]
let displayOne = show ["\\"; \\""]
let displayTwo = show ["";""]
assert le : stringLessEq "z" "a"
assert lt : stringLess "a" "z"
'''
    yield ("display", strings + [show, compare, ("probe.lem", client)],
           ["opt", "pair", "joined", "flat", "boundary", "high", "repeated", "zeroBytes", "restored",
            "displayNone", "displayMany", "displayOne", "displayTwo"],
           [b"Just (true)", b'("abc", false)', b"a,b,c", b"abc", b"a,,b", bytes([34, 255, 34, 0, 34]),
            bytes([255] * 3), b"", b"aaaaabc", b"[]", b"[true; false; true]", b'[""; ""]', b'[""; ""]'])

    # Of Ord, the signed wrappers use only (<). Keep exactly this field
    # in Basic_classes and in both original signed Num instances.
    numeric = dict(strings + [show, lines("set", 31), lines("relation", 9, 18), lines("set_extra", 13),
                              lines("basic_classes", 5, 142, 144, 148),
                              lines("string_extra", (1, 35), (49, 54), (69, 74), (80, 87), (94, 101)),
                              lines("show_extra", (1, 20))])
    numeric["num.lem"] = lines("num", 12)[1] + numeric["num.lem"] + lines(
        "num", (587, 595), 605, 635, 637, 641, 647, (1154, 1162), 1179, 1209, 1211, 1215, 1221,
        (2137, 2141), (2191, 2193))[1]
    client = """open import Num Show Show_extra
let x = show (10021 : nat)
let y = show (10021 : natural)
let i = show (intNegate 10021)
let j = show (integerNegate 10021)
let zero = show (0 : int)
let pos = show (10021 : integer)"""
    yield ("numeric", list(numeric.items()) + [("probe.lem", client)], ["x", "y", "i", "j", "zero", "pos"],
           [b"10021", b"10021", b"-10021", b"-10021", b"0", b"10021"])

    # Both helper bodies, all four wrappers, their 14 assertions and the
    # original Eq section (including the two selected overrides). The
    # executable Standard profile cannot implement polymorphic equality.
    # Keep this batch separate from the HOL4 external-only unsigned slice.
    complete = dict(numeric)
    complete.update([
        lines("basic_classes", (1, 78), 142, 144, 148),
        lines("num", 12, (33, 35), (43, 45), (52, 54), (72, 83), 123, 137, 150,
              (233, 249), (292, 300), (341, 363), (418, 435), (479, 487), (539, 561),
              (587, 603), 605, 635, 637, 641, (647, 655), (1154, 1162), (1170, 1177),
              1179, 1209, 1211, 1215, (1221, 1229), (2137, 2143), (2180, 2185), (2191, 2195)),
        lines("string_extra", (1, 106)),
    ])
    yield "decimal helpers", list(complete.items()), [], None

    # The sole synthetic dependency is a facade re-exporting the actual
    # definitions that Transform uses. All aliases retain their original RHS.
    trans = common + extra + migration(lib)
    client = """open import Transform Migration_client
let ys = legacy_both [true] [false]
val push : bool -> list bool -> list bool
let push b acc = b :: acc
let zs = legacy_folded push ys [true]
assert first : legacy_first zs
assert second : if legacy_first (legacy_rest zs) then false else true
assert seed : legacy_first (legacy_rest (legacy_rest zs))
assert nested : legacy_project false (legacy_present (legacy_present true))
assert inner : legacy_project true (legacy_present legacy_absent)
assert outer : legacy_project true legacy_absent"""
    yield "aliases", trans + [("probe.lem", client)], [], []


def build_driver():
    subprocess.run(["lake", "build", "--wfail", "+Silmaril.Logic.Lem.Library.Strings.Emitted.Thms",
                    "+Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter",
                    "+Silmaril.Logic.Lem.Library.Collections.Ordered.Defs",
                    "+Silmaril.Logic.Lem.Library.Transform.Specifications.Defs",
                    "+Silmaril.Logic.Lem.Directives.Refactoring.Imports.Link",
                    "+Silmaril.Logic.Lem.Directives.Refactoring.Imports.Thms"], check=True)


def verify(lib, dest, full_list=False):
    rows = list(fixtures(lib))
    cases = dest / "cases.json"
    cases.write_text(json.dumps([(n, (ss, names)) for n, ss, names, _ in rows]))
    build_driver()
    log = subprocess.check_output(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                                   "--run", HERE / "Standard.lean", cases], text=True)
    for row, result in zip(rows, map(json.loads, log.splitlines()), strict=True):
        name, _, _, expected = row
        if name != result["case"]:
            raise SystemExit("reordered results")
        for t in ("hol", "isabelle"):
            data = result[t]
            print(name, t, data)
            # The unsigned external-only slice omits Eq and the helper
            # bodies. On Isabelle the first wrapper should need equality.
            if name == "numeric" and t == "isabelle":
                if not data.get("error", "").endswith('unbound value "="'):
                    raise SystemExit("expected a live Isabelle decimal wrapper")
                continue
            if expected is None:
                continue
            negative = [["Probe", "lt"]] if name == "display" else []
            claims = {"display": ("le", "lt"), "numeric": (),
                      "aliases": ("first", "second", "seed", "nested", "inner", "outer")}
            if sorted(data.get("probe", [])) != [["Probe", c] for c in sorted(claims[name])]:
                raise SystemExit(f"missing or extra probe assertion in {name} ({t})")
            missing = [["Transform", n] for n in ("asr", "land", "lnot", "lor", "lsl", "lsr", "lxor", "tc")]
            if (data.get("bytes") != [list(b) for b in expected] or data["failed"] != negative
                    or (name == "aliases" and sorted(data["unavailable"]) != missing)):
                raise SystemExit(f"unexpected Standard result for {name} ({t})")

    # Use the mathematical profile without installing executable stand-ins
    # for predicate quantification or the collection operations.
    client = dest / "migration.json"
    client.write_text(json.dumps(migration(lib, collections=True, full_list=full_list)))
    sys.path.insert(0, str(HERE.parents[1]))
    from coverage import compiled_libraries, driver_environment

    env = driver_environment(dest)
    libs = compiled_libraries() if full_list else []
    mode = ["--full-list"] if full_list else []
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                    *libs, "--run", HERE / "Logical.lean", *mode, lib, client], env=env, check=True)
