"""Use the released compiler checks on the complete S3 split at both source pins."""

import json

import operators
from inventory import HERE, MAP, NS, core, prior, require

RAW_SOURCE = "7d5900b42f42d0ca528cbe9311366be45ad5bf84cbffe6550efc3cde3f96e462"
RAW_PORT = "566bf069e05c834c87c699dc3c68854a90b47212be749f545ef2cb6e981738fe"

# Raw original DAG and public comparison result, respectively. Both pins
# cover all 1,046 source modules in the earlier and later import orders.
HISTORY = {
    "previous": ("517f7f4c2133673cffe3921489364ddc0d23301ad83fb23551d4286a4b5a1824",
                 "200bdce79a9808464eae2abf102be2e30c62cbcb1d6bb01ce8d75c1ebf9f915e"),
    "current": ("36bfed796975c6163361f0129a011d70b6409501f067038acf2046af9a379293",
                "e7a3385bc9c4bd99ebec6f443505b67dfa4a946a60938be369e44b8e56727f38"),
}


def audit():
    """Lift the eight-stem limit of the core driver and admit the second proof directory."""
    code = core.audit()
    start = code.index("    let some owner := env.getModuleIdxFor? n")
    end = code.index("    unless seen.contains n", start)
    code = code[:start] + code[end:]
    code = code.replace("expected.size == 75", "expected.size == 239")
    test = "mod == `Silmaril.Proofs.SSA.KrishnaswamiSplitS3.Thread ++ stem"
    code = code.replace(test, test + " ||\n          " + test.replace("SplitS3", "SplitTransitions"))
    return operators.snapshot(code)


def fingerprints(data, legacy):
    lines = data.splitlines(keepends=True)
    require(len(lines) == 3 * 259, "Incomplete raw/paired snapshot")
    raw, paired = b"".join(lines[::3]), b"".join(lines[1::3])
    streams = (raw, paired) if legacy else (paired, raw)
    require(tuple(map(prior.digest, streams)) == (RAW_SOURCE, RAW_PORT),
            "Different native or paired snapshot")
    dependent = dict(prior.rows(MAP))
    refs, extra = 0, 0
    counts = {True: [], False: []}
    for line, other, count in zip(lines[::3], lines[1::3], lines[2::3], strict=True):
        n, (_, (k, (_, (_, (_, body))))) = json.loads(line)
        hits = int(count)
        source, port = (line, other) if legacy else (other, line)
        require(hits == source.count(b'["const","Union.union",') == source.count(b'["const","Finset.instUnion",')
                == port.count(b'["const","Max.max",') == port.count(b'["const","Finset.instMax",'),
                "Unpaired raw operator at " + n)
        require(hits >= 0 and (hits != 0) == (line != other), "Incorrect union count for " + n)
        counts[bool(prior.belongs(n, dependent))].append(hits)
        if k == "theorem":
            refs += len(body)
            if n in dependent:
                extra += len(body)
    require((refs, extra) == (2347, 2307), "Different proof boundaries")
    for dep, expected in [(False, (83, 21, 116)), (True, (176, 38, 208))]:
        seen = counts[dep]
        require((len(seen), sum(h != 0 for h in seen), sum(seen)) == expected,
                "Different affected rows or union applications")
    return streams


def compare(tmp, imports, directory="."):
    mode = "source" if imports == ["SSA"] else "port"
    data = core.lean(tmp, "--run", tmp / "Audit.lean", mode, tmp / "table", tmp / "current",
                     tmp / "keys", *imports, cwd=directory)
    streams = fingerprints(data, mode == "source")
    # Changing either compiler spelling or an application count must fail,
    # even if only one of the two streams is damaged.
    for before, after in ((b'"Union.union"', b'"Other.union"'), (b'"Max.max"', b'"Other.max"'),
                          (b"\n0\n", b"\n1\n")):
        require(before in data, "Missing negative control")
        try:
            fingerprints(data.replace(before, after, 1), mode == "source")
        except ValueError:
            continue
        raise ValueError("Accepted an altered snapshot")
    print(f"{mode} matched both fingerprints, 324 unions in 59 of 259 records and 2,347 theorem uses.")
    return streams


def original_clients(tmp, directory, current):
    text = (HERE / "Macro.lean").read_text().split("/-!", 1)[1]
    src = "import SSA\n/-!" + text.replace("SSA.Std.sigD16", "SSA.SC.Std.sig").replace(
        "SSA.Std.numTD16", "SSA.SC.Std.numT")
    if current:
        text = (HERE / "Clients.lean").read_text().split("universe u", 1)[1]
        text = text.replace("open _root_.SSA.Ve2a996fe.SC.Pool\n", "")
        text = text.replace("SSA.Pool", "SSA.SC.Pool").replace(NS, "SSA.SC.Pool")
        src += "\nuniverse u" + text
    (tmp / "Original.lean").write_text(src)
    core.lean(tmp, tmp / "Original.lean", cwd=directory)


def executable(tmp, name, directory):
    driver = tmp / "Cumulative.lean"
    cfile = tmp / (name + ".c")
    core.lean(tmp, "-c", cfile, driver, cwd=directory)
    prior.run("lake", "env", "leanc", "-O2", "-o", tmp / name, cfile, cwd=directory)
    return tmp / name


def cumulative(tmp, orders, dirs):
    """Check both full DAGs without installing any set-operator aliases."""
    source = (prior.CUMULATIVE / "Declarations.lean").read_text()
    marker = '  | "verify" :: path :: base :: roots =>'
    require(source.count(marker) == 1, "Cannot specialize cumulative driver")
    counts = {"previous": (1046, 22624, 22632), "current": (1046, 22621, 22629)}
    cases = "".join(f'  | "split-{k}" :: path :: base :: roots => verify true path [base] roots {v}\n'
                    for k, v in counts.items())
    (tmp / "Cumulative.lean").write_text(operators.cumulative(source.replace(marker, cases + marker)))
    checker = executable(tmp, "verify", ".")
    exporter = executable(tmp, "export", dirs[1])
    for key, directory in zip(counts, dirs, strict=True):
        if directory is None:
            continue
        out = tmp / "original.jsonl"
        with out.open("wb") as stream:
            prior.run("lake", "env", exporter, "export-113", cwd=directory, output=stream)
        raw, expected = HISTORY[key]
        require(prior.digest(out.read_bytes()) == raw, "Different original " + key + " DAG")
        results = []
        for imports in orders:
            data = prior.run("lake", "env", checker, "split-" + key, out, tmp / key, *imports)
            results.append(prior.digest(data))
        require(results[0] == results[1] == expected, "Different " + key + " cumulative comparison")
        print(f"{key} in both orders: {counts[key][2]} occurrences, SHA-256 {results[0]}")
