"""Aligned compiler inventories for the two forward editions."""

from pathlib import Path
import sys

import owners
import threads

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "forward-step"))
import step

POOL = threads.POOL
HERE = Path(__file__).resolve().parent
# The three old heap lemmas were replaced by the product argument upstream.
RETIRED = {"fwd_heap_congr", "heapRel_change", "heapRel_tbl"}


def aligned(history, pin):
    old = {}
    for name, (stem, public, kind) in history.items():
        if not stem.startswith(("PoolLazyFwd", "PoolLazyS4")):
            continue
        key = name.removeprefix(POOL)
        root = key.partition(".")[0]
        if key in RETIRED or root in {"instDecidableEqFLx", "instDecidableEqFRx"}:
            continue
        if root in {"TakeChain", "RawChain", "FLx", "FRx"} and key.endswith((".recOn", ".casesOn", ".below")):
            continue
        if kind in {"ctor", "rec", "helper", "derived", "projection"} and root not in {"FwdAt", "OLOk", "S4At"}:
            continue
        old[name] = (stem, name, public, kind.removeprefix("noncomputable "))
    if len(old) != 311:
        raise ValueError("Expected 244 prior commands and 67 members of the affected structures")
    path = HERE / (pin[:8] + ".tsv")
    for line in path.read_text().splitlines()[1:]:
        stem, src, public, kind = line.split("\t")
        old[src] = (stem, src, public, kind)
    if len(old) != {threads.FIRST: 437, threads.LAST: 460}[pin]:
        raise ValueError("Different aligned public inventory")
    return sorted(old.values())


def write(directory, history):
    """Give both compilers the same public name map, including earlier carriers."""
    names = {n: (stem, n, p, k) for f in step.HISTORY for stem, n, p, k in step.prior_rows(f)}
    names.update({n: (stem, n, p, k) for n, (stem, p, k) in history.items()})
    # The round history and the token set retain their SC namespace.
    for key in ("Rd", "RStart", "Rounds", "Colours", "tk"):
        n = POOL + key
        names[n] = ("PoolSides" if key == "tk" else "PoolColours", n, n, "same")
    (directory / "prior.tsv").write_bytes(threads.table(list(names.values())))
    for pin in threads.GROUP:
        (directory / (pin[:8] + ".tsv")).write_bytes(threads.table(aligned(history, pin)))
