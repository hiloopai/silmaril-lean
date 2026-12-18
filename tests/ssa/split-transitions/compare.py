"""Use the released compiler checks on the complete S3 split at both source pins."""

import json

from inventory import HERE, MAP, NS, core, prior, require

RECORD = "566bf069e05c834c87c699dc3c68854a90b47212be749f545ef2cb6e981738fe"


def audit():
    """Lift the eight-stem limit of the core driver and admit the second proof directory."""
    code = core.audit()
    start = code.index("    let some owner := env.getModuleIdxFor? n")
    end = code.index("    unless seen.contains n", start)
    code = code[:start] + code[end:]
    code = code.replace("expected.size == 75", "expected.size == 239")
    test = "mod == `Silmaril.Proofs.SSA.KrishnaswamiSplitS3.Thread ++ stem"
    return code.replace(test, test + " ||\n          " + test.replace("SplitS3", "SplitTransitions"))


def compare(tmp, imports, directory="."):
    mode = "source" if imports == ["SSA"] else "port"
    data = core.lean(tmp, "--run", tmp / "Audit.lean", mode, tmp / "table", tmp / "current",
                     tmp / "keys", *imports, cwd=directory)
    require(prior.digest(data) == RECORD, "Different " + mode + " declarations or proof references")
    dependent = dict(prior.rows(MAP))
    refs, extra = 0, 0
    for line in data.splitlines():
        n, (_, (k, (_, (_, (_, body))))) = json.loads(line)
        if k == "theorem":
            refs += len(body)
            if n in dependent:
                extra += len(body)
    require((len(data.splitlines()), refs, extra) == (259, 2347, 2307), "Different proof boundaries")
    print(f"{mode} matched 259 records and 2,347 named theorem references.")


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
    """Keep the cumulative exporter and checker intact. Add two strict table sizes in scratch."""
    source = (prior.CUMULATIVE / "Declarations.lean").read_text()
    marker = '  | "verify" :: path :: base :: roots =>'
    require(source.count(marker) == 1, "Cannot specialize cumulative driver")
    counts = {"previous": (1046, 22624, 22632), "current": (1046, 22621, 22629)}
    cases = "".join(f'  | "split-{k}" :: path :: base :: roots => verify true path [base] roots {v}\n'
                    for k, v in counts.items())
    (tmp / "Cumulative.lean").write_text(source.replace(marker, cases + marker))
    checker = executable(tmp, "verify", ".")
    exporter = executable(tmp, "export", dirs[1])
    for key, directory in zip(counts, dirs, strict=True):
        if directory is None:
            continue
        out = tmp / "original.jsonl"
        with out.open("wb") as stream:
            prior.run("lake", "env", exporter, "export-113", cwd=directory, output=stream)
        results = []
        for imports in orders:
            data = prior.run("lake", "env", checker, "split-" + key, out, tmp / key, *imports)
            results.append(prior.digest(data))
        require(results[0] == results[1], "Import order changed the " + key + " comparison")
        print(f"{key} in both orders: {counts[key][2]} occurrences, SHA-256 {results[0]}")
