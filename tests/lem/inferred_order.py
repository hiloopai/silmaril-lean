#!/usr/bin/env python3
"""Compare unsigned exports with Lem's inferred profiles and emitted dictionary arguments."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import HERE, REV, ROOT, URL, fetch, run
from coverage import TARGETS, driver_environment, inputs
from checkpoint import compiled_standard


FLAGS = {**TARGETS, "ocaml": "-ocaml"}
ORDER = "Silmaril.Logic.Lem.CrossTarget.Order"


def printed(src, path, out):
    """The environment precedes backend rewriting. Compare separate compiler runs."""
    stem = Path(path).stem
    module = stem.capitalize()
    envs, code = [], {}
    for t, flag in FLAGS.items():
        dest = out / stem / t
        dest.mkdir(parents=True)
        r = subprocess.run([src / "bin/lem", flag, "-print_env", "-wl", "ign", "-outdir", dest, path],
                           cwd=src, env=dict(os.environ, LEMLIB="library"), capture_output=True, text=True)
        if path == "library/transform.lem":
            if not r.returncode or "unbound variable: find_non_pure" not in r.stderr:
                raise ValueError(f"changed negative control on {t}")
            continue
        if r.returncode:
            raise ValueError(f"{path}, {t}: {r.stderr}")
        ext = {"hol": "Script.sml", "isabelle": ".thy", "ocaml": ".ml"}[t]
        main, = [p for p in dest.glob("*" + ext) if not p.name.endswith("Auxiliary" + ext)]
        code[t] = re.sub(r"\(\*.*?\*\)", "", main.read_text(encoding="utf-8"), flags=re.S)
        modules = sorted(re.findall(r"^module (\w+) = struct$", r.stdout, re.M))
        section, = re.findall(rf"^module {module} = struct\n(.*?)^end$", r.stdout, re.M | re.S)
        values = re.findall(r"^  val ([^\n]+?) : (.*?)(?=^  \S|\Z)", section, re.M | re.S)
        envs.append((modules, [(name, " ".join(sig.split())) for name, sig in values]))
    if not envs:
        return None
    if not all(e == envs[0] for e in envs):
        raise ValueError(f"different imports or profiles for {path}")
    modules, values = envs[0]
    if modules.count(module) != 1 or len(dict(values)) != len(values):
        raise ValueError(f"ambiguous printed environment for {path}")
    return modules, values, code


def as_lem(spec):
    if " => " not in spec:
        return spec
    prefix, body = spec.split(" => ", 1)
    # print_env juxtaposes parenthesized class predicates, unlike the grammar.
    return re.sub(r"\((\w+(?:\.\w+)* '\w+)\)", r"\1",
                  prefix.replace(") (", "), (")) + " => " + body


def prefixes(code, name, expected):
    patterns = {"ocaml": rf"^let (?:rec )?{name}\b", "hol": rf"^ *\(\({name}:[^\n]*?\)(?=dict_| \w)",
                "isabelle": rf"^ +\\<open> {name}\b"}
    for target, text in code.items():
        prefix, = re.findall(patterns[target] + r"((?:\s*dict_\w+)*)", text, re.M)
        if prefix.split() != expected[target]:
            raise ValueError(f"changed {name} {target} arguments: {prefix}")


def consumer(src, out):
    fixture = (ROOT / (ORDER.replace(".", "/") + "/Tests.lean")).read_text(encoding="utf-8")
    source, = re.findall(r'"check.lem" => "([^"]*)"', fixture)
    (src / "check.lem").write_text(source, encoding="utf-8")
    _, profiles, code = printed(src, "check.lem", out)
    if dict(profiles)["select"] != "forall 'a 'b. (Check.Flag 'a) (Check.Flag 'b) => 'b -> 'a -> bool":
        raise ValueError("changed select type")
    prefixes(code, "select", {t: ["dict_Check_Flag_a", "dict_Check_Flag_b"] for t in FLAGS})
    for text in code.values():
        if "select instance_Check_Flag_list_dict instance_Check_Flag_bool_dict" not in " ".join(text.split()):
            raise ValueError("different dictionary choice at client")
    probe = out / "probe.ml"
    probe.write_text(code["ocaml"] + """
let no = {flag_method = fun _ -> false}
let yes = {flag_method = fun _ -> true}
let () = assert (not client && not (select no yes true false) && select yes no true false)
""", encoding="utf-8")
    run("ocaml", probe)


def verify(rows, emitted):
    changed, checked = {}, 0
    for row in rows:
        owner, name = row["key"]
        result = row["result"]
        if "error" in result:
            raise ValueError(row)
        p, s = result["params"], result["slots"]
        if p != sorted(p) or s != sorted(s):
            changed[f"{owner}.{name}"] = (p, s)
        if not s or row["inline"]:
            continue
        cs = re.findall(r"(\w+\.\w+) '(\w+)", row["spec"].split(" => ")[0])
        if len(cs) != len(s):
            raise ValueError(row)
        args = [f"dict_{path.replace('.', '_')}_{v}" for path, v in cs]
        # Ord survives on all three. Eq, SetType and MapKeyType here
        # have all methods inlined or omitted on the two prover targets.
        native = [arg for (path, _), arg in zip(cs, args) if path == "Basic_classes.Ord"]
        prefixes(emitted[owner], name, dict(ocaml=args, hol=native, isabelle=native))
        checked += 1
    expected = {"Map.map_setElemCompare": ([3, 2, 1, 0, 4], [3, 2, 1, 0, 5, 4]),
                "Either.either_setElemCompare": ([3, 1, 2, 0], []),
                "List.mapiAux": ([1, 0], []), "Maybe.maybeCompare": ([1, 0], [])}
    for n, width in enumerate(("pair", "triple", "quadruple", "quintuple", "sextuple"), 2):
        order = list(reversed(range(n)))
        for suffix in ("", "Eq"):
            name = width + ("Less" if n == 2 else "Greater") + suffix
            expected["Basic_classes." + name] = (order, order)
            args = " ".join("dict_Basic_classes_Ord_" + c for c in reversed("abcdef"[:n]))
            for text in emitted["Basic_classes"].values():
                if width + "Less" + suffix + " " + args + " y" not in " ".join(text.split()):
                    raise ValueError(f"different reversal in {width}Greater{suffix}")
    if changed != expected or len(rows) != 50 or checked != 23:
        raise ValueError(f"{len(rows)} keys, {checked} prefixes, {changed}")
    maps = emitted["Map"]
    for t, g in (("hol", "FMAP_TO_SET"), ("isabelle", "map_to_set")):
        if f"cmp ({g} x) ({g} y)" not in " ".join(maps[t].split()):
            raise ValueError(f"different map conversions on {t}")
    text = " ".join(maps["ocaml"].split())
    if re.findall(r"dict_Basic_classes_SetType_(\w)\.setElemCompare_method", text.split("let map_setElemCompare")[1]) != list("dcba"):
        raise ValueError("different fields for OCaml bindings")
    args = " ".join("dict_Basic_classes_SetType_" + c for c in "baba")
    if f"map_setElemCompare {args} dict_Map_MapKeyType_a dict_Map_MapKeyType_a compare x y" not in text:
        raise ValueError("different Map instance arguments")


def compare(work, src, jobs):
    paths = sorted(p for p, x in inputs(src, work).items() if x["group"] == "library")
    roots = {Path(p).stem.capitalize(): p for p in paths}
    profiles, batches, emitted = [], [], {}
    consumer(src, work)
    with ThreadPoolExecutor(jobs) as pool:
        refs = pool.map(lambda path: printed(src, path, work), paths)
        for path, ref in zip(paths, refs, strict=True):
            if ref is None:
                continue
            modules, specs, code = ref
            owner = Path(path).stem.capitalize()
            emitted[owner] = code
            profiles.extend(([owner, k], as_lem(s)) for k, s in specs)
            batches.append([path, *sorted(roots[m] for m in modules if m != owner)])
    if len(paths) != 30 or len(batches) != 29:
        raise ValueError("unexpected library inventory")
    spec_file = work / "profiles.json"
    spec_file.write_text(json.dumps(profiles), encoding="utf-8")
    run("lake", "build", "--wfail", "+" + ORDER + ".Tests")
    env = driver_environment(work, coverage=True)
    cmd = ["lake", "env", "lean", "-s", "262144", "-DautoImplicit=false", "-DwarningAsError=true",
           *compiled_standard(work), "--run", HERE / "InferredOrder.lean", src]

    def replay(group):
        tag, chunk = group
        manifest = work / f"batch{tag}.json"
        manifest.write_text(json.dumps([(tag == 0, paths) for paths in chunk]), encoding="utf-8")
        result = list(map(json.loads, run(*cmd, manifest, spec_file, env=env).splitlines()))
        if len(result) != len(chunk) * 2 or result[::2] != result[1::2]:
            raise ValueError(f"different linked selections in batch {tag}")
        return [x for xs in result[::2] for x in xs]

    batches.sort(key=len, reverse=True)
    whole = sorted(b[0] for b in batches)
    chunks = [[whole], *(batches[i::jobs] for i in range(jobs))]
    with ThreadPoolExecutor(jobs) as pool:
        combined, *separate = pool.map(replay, enumerate(chunks))
    rows = sorted(combined, key=lambda r: r["key"])
    if rows != sorted(sum(separate, []), key=lambda r: r["key"]):
        raise ValueError("different profiles at an individual root")
    verify(rows, emitted)
    return dict(lem=REV, silmaril=run("git", "rev-parse", "HEAD", text=True).strip(),
                dirty=bool(run("git", "status", "--porcelain")), roots=whole, exports=rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repository", nargs="?", type=Path, help="optional local Lem mirror")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    if not 1 <= args.jobs <= 29:
        ap.error("expected 1 to 29 jobs")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        src = fetch(work, str(args.repository.resolve()) if args.repository else URL)
        run("make", "bin/lem", cwd=src)
        result = compare(work, src, args.jobs)
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("50 inferred exports aligned separately and jointly. 23 emitted prefixes checked per target.")
