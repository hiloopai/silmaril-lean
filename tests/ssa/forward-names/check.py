"""Rebuild and audit Neel Krishnaswami's three forward increments in fresh directories."""

from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

TEST = Path("tests/ssa/forward-names")
TOPICS = ["KrishnaswamiFwdEnvRest", "KrishnaswamiForwardNames"]
HEADERS = [Path("Silmaril/SSA") / topic for topic in TOPICS]
PROOFS = [Path("Silmaril/Proofs/SSA") / topic for topic in TOPICS]
CLIENTS = [Path("tests/ssa/fwd-env-rest") / (s + ".lean") for s in ("Cases", "Fork", "Join")]
CLIENTS += [TEST / (s + ".lean") for s in ("Relations", "Stage", "StandIns", "Thread", "Witnesses")]
ORDERS = ("Forward", "Reverse")
LEAN = ("lean", "-DwarningAsError=true")


# SHA-256 over the complete, newline-terminated stdout of Snapshot.lean,
# before the Finset translation. Pairs are (Silmaril nightly, Lean 4.34.0).
DIGESTS = {
    "f0941925": ("076c0271d45357d7495f8453cb188d075cd2b27ccccbe2cf7344ebf7d9f40a52",
                 "d8f3000f9fa8a9a0f19d724d80e2de7da4cae8a15375c81c6edad75a11d72d92"),
    "086d6bf5": ("423929071154f1271d5f8461c5ffa8a17992279bd17ae9e41ca182d62fd86333",
                 "8a57fd706660c06888c590e6175d57c6f170e9d7a201156299504e1df47558a6"),
    "96c4f21a": ("72755e973eb20655923000fe69bccf835113c0cc87f4bddf548731258078d5a6",
                 "061a4eb64d5ea1aae2ce7621b31662f4a016b67e47dc167c4da024dd91f0ba69"),
}


def verify_digest(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Unexpected snapshot digest for {path.name}")


def snapshots(tmp, order, env):
    for pin, (nightly, original) in DIGESTS.items():
        tables = [TEST / "owners" / (pin + ".tsv")]
        if pin != "f0941925":
            tables.append(TEST / (pin + ".tsv"))
        raw, paired = tmp / (pin + ".txt"), tmp / (pin + ".paired.txt")
        with raw.open("wb") as f:
            run(*LEAN, "--run", TEST / "Snapshot.lean", "--paired", paired,
                order, *tables, env=env, stdout=f)
        verify_digest(raw, nightly)
        verify_digest(paired, original)
        print(order, pin, "both pinned fingerprints match", flush=True)
        if "SNAPSHOTS" in os.environ:
            source = Path(os.environ["SNAPSHOTS"])
            run("cmp", source / raw.name, paired)
            run("cmp", source / paired.name, raw)
            print(order, pin, "both original-compiler streams match", flush=True)


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def name(path):
    return ".".join(path.with_suffix("").parts)


def build(tmp, sources, workers):
    """Use only prepared predecessor objects. Compile the topic from source every time."""
    objects = tmp / "obj"
    inputs = tmp / "src"
    paths = os.environ["LEAN_PATH"]
    for region in ("Silmaril/SSA", "Silmaril/Proofs/SSA"):
        dest = objects / region
        dest.mkdir(parents=True)
        for base in paths.split(os.pathsep):
            for p in (Path(base) / region).glob("*"):
                if p.name not in TOPICS and not (dest / p.name).exists():
                    (dest / p.name).symlink_to(p.resolve())
    env = dict(os.environ, LEAN_PATH=str(objects) + os.pathsep + paths)
    files = {name(p): p for p in sources}
    graph = {}
    for mod, path in files.items():
        src = inputs / path
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(sources[path])
        imports = re.findall(r"^(?:public )?import (\S+)", sources[path], re.M)
        graph[mod] = {n.replace("«", "").replace("»", "") for n in imports} & files.keys()

    def compile_module(mod):
        file = files[mod]
        obj = objects / file.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run(*LEAN, "-R", inputs, "-o", obj, inputs / file, env=env)

    sorter = TopologicalSorter(graph)
    sorter.prepare()
    while sorter.is_active():
        ready = sorter.get_ready()
        list(workers.map(compile_module, ready))
        sorter.done(*ready)
    print(tmp.name, "strict build of", len(files), "modules", flush=True)
    return env


def test(tmp, workers):
    headers = sorted(p for d in HEADERS for p in d.rglob("*.lean"))
    proofs = sorted(p for d in PROOFS for p in d.rglob("*.lean"))
    sources = {p: p.read_text() for p in headers + proofs + CLIENTS}
    modules = tmp / "modules"
    modules.write_text("".join(name(p) + "\n" for p in headers))
    groups = ["ForwardHeap", "StageInvariant", "FwdEnvRest", "ForwardNames.Thread", "ForwardNames.StandIns"]
    for order in ORDERS:
        topics = groups if order == "Forward" else groups[::-1]
        imports = ["Silmaril.SSA.Krishnaswami" + s + ".Thms" for s in topics]
        imports += ["Silmaril.SSA.KrishnaswamiForwardNames." + s for s in ("Defs", "Thms")]
        imports += [f"tests.ssa.«{p.parent.name}».{p.stem}" for p in CLIENTS]
        sources[Path(order + ".lean")] = "module\n\n" + "".join("import " + m + "\n" for m in imports)
    env = build(tmp / "topic", sources, workers)
    kernels = [workers.submit(run, "leanchecker", "--fresh", order, env=env) for order in ORDERS]
    for guide in ("fwd-env-rest", "forward-names"):
        path = Path("docs/ssa/ssa-v2") / ("krishnaswami-" + guide + ".md")
        for code in re.findall(r"```lean\n(.*?)```", path.read_text(), re.S):
            snippet = tmp / "Guide.lean"
            snippet.write_text(code)
            run(*LEAN, snippet, env=env, stdout=subprocess.DEVNULL)

    # Re-elaborate the author proofs directly in the header namespaces. These
    # temporary modules have no proof imports and cannot call the forwarders.
    ref = {}
    for p in headers:
        if "Comparison" in p.parts:
            continue
        proof = Path("Silmaril/Proofs", *p.parent.parts[1:]).with_suffix(".lean")
        if p.name == "Thms.lean" and proof in sources:
            ref[p] = re.sub(r"(?<!\w)proof_", "", sources[proof])
        else:
            ref[p] = sources[p]
    build(tmp / "reference", ref, workers)
    run(*LEAN, TEST / "Snapshot.lean", env=env)
    for order in ORDERS:
        run(*LEAN, "--run", TEST / "Audit.lean", order, TEST / "owners", modules, env=env)
        run(*LEAN, "--run", TEST / "Proofs.lean", tmp / "reference/obj", order, modules, env=env)
        snapshots(tmp, order, env)
    for order, job in zip(ORDERS, kernels):
        job.result()
        print(order, "fresh kernel passed", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as d, ThreadPoolExecutor(int(os.getenv("JOBS", "4"))) as workers:
        test(Path(d), workers)
