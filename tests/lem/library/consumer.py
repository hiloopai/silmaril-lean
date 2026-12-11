"""Replay clients of whole library files, manual displays and explicit scalar slices."""

from hashlib import sha256
import json
from pathlib import Path
import re
import shutil

from check import HERE, run
from link import assertions, translate

KINDS = ("nat", "natural", "int", "integer")
SAMPLES = [(0, 0), (0, 3), (3, 0), (2, 2), (3, 5), (17, 11)]
FACADE_CLIENT = """open import Facade
let show s = print_string s
let report : string -> unit = print_endline
assert yes : not (true --> false)
assert negative : xor false false
"""
MANUAL_CLIENT = """open import Bool
assert yes : true && not false
assert negative : true && not true
"""
FAILURE_CLIENT = """open import Assert_extra
let test : unit = ensure false "test"
assert first : fail
assert second : failwith "message"
"""


def scalar_slice(src, name, row):
    """Use the line sites resolved independently for each target. Keep OCaml mappings for replay."""
    lines = (src / name).read_bytes().splitlines(keepends=True)
    numbers = set()
    for target in ("hol", "isabelle"):
        for sites in row[target]["scalarBindings"].values():
            numbers.update((sites["val"], sites["representation"]))
        numbers.update(site["line"] for site in row[target]["inventory"] if site["kind"] == "backendImport")
    names = row["hol"]["scalarBindings"].keys()
    for i, line in enumerate(lines, 1):
        text = line.decode()
        if (re.match(r"^declare .* rename module =", text)
                or re.match(r"^type (natural|int|integer)\s*$", text)
                or re.match(r"^declare ocaml +target_rep type (numeral|nat|natural|int|integer|char|string) ", text)):
            numbers.add(i)
        if text.startswith("class inline ( Numeral ") or text.strip() in {f"instance (Numeral {k})" for k in KINDS}:
            if lines[i + 1].strip() != b"end":
                raise SystemExit(f"unexpected numeral block at {name}:{i}")
            numbers.update((i, i + 1, i + 2))
        m = re.match(r"^declare ocaml +target_rep function (\w+) ", text)
        if m and m[1] in names:
            numbers.add(i)
    data = b"".join(lines[i - 1] for i in sorted(numbers))
    return (Path(name).name, data.decode()), {"lines": sorted(numbers), "sha256": sha256(data).hexdigest()}


def backend_lines(data):
    # One source import can name several theories.
    return {s["line"] for s in data["inventory"] if s["kind"] in {"termRep", "backendImport"}}


def scalar_client():
    text = r"""open import Num String
let numbers = [natLess (2 : nat) (3 : nat); naturalLess (3 : natural) (2 : natural);
  intLess (0 : int) (19 : int); integerLess (23 : integer) (7 : integer)]
let bytes = toString [#'\xFF'; #'\x00']
let len s = stringLength (toString (toCharList s))
let sizes = [len "é"; len "ab\n"; len ""; len bytes]
"""
    for k in KINDS:
        neg = f"; {k}Less ({k}Negate a) ({k}Minus b b)" if k.startswith("int") else ""
        text += f"""
val probe{k} : numeral -> numeral -> list bool
let probe{k} x y =
  let a = {k}FromNumeral x in
  let b = {k}FromNumeral y in
  [ {k}Less a b; {k}LessEqual a b; {k}Greater a b; {k}GreaterEqual a b;
    {k}Less ({k}Minus a b) ({k}Minus b b); {k}Less ({k}Add a b) ({k}Mult a b){neg} ]
"""
    return text


def ocaml_probes(src, d):
    lib = src / "ocaml-lib"
    files = ["num_impl_zarith/big_int_impl.ml", "nat_big_num.ml", "nat_num.ml", "xstring.ml"]
    for f in files:
        shutil.copy(lib / f, d)
    # Probe the installed numeral dictionaries separately from direct conversions.
    main = """let array f xs = "[" ^ String.concat "," (List.map f xs) ^ "]"
let sample probe (x,y) = array string_of_bool (probe (Nat_big_num.of_int x) (Nat_big_num.of_int y))
let () = print_endline (array string_of_int (List.map Char.code (Xstring.explode Consumer.bytes)))
let () = print_endline (array string_of_int Consumer.sizes)
let () = print_endline (array string_of_bool Consumer.numbers)
"""
    main += "let inputs = [" + ";".join(f"({x},{y})" for x, y in SAMPLES) + "]\n"
    for k in KINDS:
        main += f"let () = print_endline (array (sample Consumer.probe{k}) inputs)\n"
    (d / "main.ml").write_text(main, encoding="utf-8")
    run("ocamlfind", "ocamlc", "-package", "zarith", "-linkpkg", "-o", "replay",
        *(Path(f).name for f in files), "lem_num.ml", "lem_string.ml", "consumer.ml", "main.ml", cwd=d)
    result = map(json.loads, run(d / "replay", cwd=d).splitlines())
    return dict(zip(("bytes", "sizes", "literals", *KINDS), result, strict=True))


def expected_probes():
    result = {"bytes": [255, 0], "sizes": [2, 3, 0, 2], "literals": [True, False, True, False]}
    for k in KINDS:
        signed = k.startswith("int")
        result[k] = [[x < y, x <= y, x > y, x >= y, signed and x < y, x + y < x * y]
                     + ([x > 0] if signed else []) for x, y in SAMPLES]
    return result


def replay(src, work, rows, targets, catalog):
    by_path = {r["path"]: r for r in rows}
    complete = [(f, (src / "library" / f).read_bytes().decode()) for f in ("bool.lem", "debug.lem")]
    complete.append(("facade.lem", "include import Bool Debug"))
    sources, slices = [], {}
    for name in ("library/num.lem", "library/string.lem"):
        source, slices[name] = scalar_slice(src, name, by_path[name])
        sources.append(source)
    failure = [("assert_extra.lem", (src / "library/assert_extra.lem").read_bytes().decode())]
    manual = "\n".join((src / "manual" / f"display{i}.lem").read_bytes().decode() for i in (42, 44))
    cases = {"facade": (complete, FACADE_CLIENT, []), "failure": (failure, FAILURE_CLIENT, []),
             "manual": ([("bool.lem", manual)], MANUAL_CLIENT, []), "scalar": (sources, scalar_client(), SAMPLES)}
    casefile = work / "clients.json"
    casefile.write_text(json.dumps([(files, (text, args)) for files, text, args in cases.values()]), encoding="utf-8")
    output = run("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run",
                 HERE / "library/Consumer.lean", casefile)
    records = list(map(json.loads, output.splitlines()))
    result = {}
    for (name, (imports, client, _)), hol, isa in zip(cases.items(), records[::2], records[1::2], strict=True):
        # Assert_extra is an actual upstream dependency in LEMLIB. Its OCaml
        # code raises, so compare only typechecking and emission there.
        files = [] if name == "failure" else imports
        for flag in (*targets.values(), "-ocaml"):
            d = work / (name + flag)
            r = translate(src, d, [*files, ("consumer.lem", client)], flag)
            if r.returncode:
                raise SystemExit(f"{name} {flag} translation failed: {r.stderr}")
        result[name] = {"hol": hol, "isabelle": isa}
        for target, data in result[name].items():
            # Translate the original inventory into source coordinates of
            # the linked inputs, independently of the chosen hook.
            expected = []
            if name == "scalar":
                for path, cut in slices.items():
                    lines = backend_lines(by_path[path][target])
                    expected.extend([Path(path).name, i] for i, original in enumerate(cut["lines"], 1)
                                    if original in lines)
            elif name == "manual":
                shift = (src / "manual/display42.lem").read_bytes().count(b"\n") + 1
                for block, start in ((42, 0), (44, shift)):
                    lines = backend_lines(by_path[f"manual/display{block}.lem"][target])
                    expected.extend(["bool.lem", n + start] for n in lines)
            else:
                for file, _ in imports:
                    if file != "facade.lem":
                        expected.extend([file, n] for n in backend_lines(by_path["library/" + file][target]))
            typed = sorted(site for site in expected if site[0] == "bool.lem")
            foreign = sorted(site for site in expected if site[0] != "bool.lem")
            if sorted(data["typedReplacements"]) != typed or sorted(data["foreignSites"]) != foreign:
                raise SystemExit(f"{name} backend sites disagree with the selected source for {target}")
        if name in ("facade", "manual"):
            if name == "facade":
                # The original Bool auxiliary assertions have their own full replay.
                (d / "lem_boolAuxiliary.ml").rename(work / "lem_boolAuxiliary.ml")
            labels = [[["Consumer", "yes"], True], [["Consumer", "negative"], False]]
            assertions(d, labels)
            for target, data in result[name].items():
                claims = by_path["library/bool.lem"][target]["standard"]["claims"] if name == "facade" else []
                if data["claims"] != claims + labels:
                    raise SystemExit(f"{name} continuation failed for {target}")
        elif name == "failure":
            claims = [[["Consumer", label], False] for label in ("first", "second")]
            metadata = [["Assert_extra", site] for site in
                        ("module rename", "backend imports", "target_rep failwith")]
            for target, data in result[name].items():
                if (data["claims"] != claims or data["keys"] != [["Assert_extra", "failwith"]]
                        or data["metadata"] != metadata):
                    raise SystemExit(f"Assert_extra point interpretation failed for {target}")
        else:
            probes = ocaml_probes(src, d)
            if probes != expected_probes():
                raise SystemExit("OCaml scalar results disagree with the mathematical profile")
            keys = sorted(k for k, _ in catalog)
            metadata = [[k, "target_rep " + v] for k, v in keys]
            keys = sorted(keys + [["Num", "fromNumeral"]])
            metadata.append(["Num", "#qualified:fromNumeral"])
            text = dict(imports)["num.lem"].encode()
            for k in KINDS:
                start = text.index(f"instance (Numeral {k})".encode())
                metadata.append(["Num", f"#instance:{start}"])
            metadata.extend([[m, "module rename"] for m in ("Num", "String")])
            for target, data in result[name].items():
                theory = [[m, "backend imports"] for m in (["Num", "String"] if target == "hol" else ["Num"])]
                if sorted(data["keys"]) != keys or sorted(data["metadata"]) != sorted(metadata + theory):
                    raise SystemExit(f"incomplete scalar installations for {target}")
                if data["probes"] != probes:
                    raise SystemExit(f"scalar replay disagrees with OCaml for {target}")
    result["failure"]["ocaml"] = "emission only"
    result["manual"].update(blocks=[42, 44], module="Bool")
    result["scalar"].update(slices=slices, samples=SAMPLES)
    return result
