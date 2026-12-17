"""Check Neel Krishnaswami's guarded forward simulation and continuation case."""

from importlib import import_module
from pathlib import Path

import guard

prior = import_module("forward-chain.check_source")
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = guard.DOC / "delta-forward-guard.tsv"
TABLES = {pin: guard.DOC / f"forward-guard-{pin[:8]}-names.tsv" for pin in guard.GROUP}
HASHES = {
    **{p: prior.HASHES[p] for p in guard.HISTORY},
    TABLES[guard.GUARD]: "4b5020ae8f526b126cc33c58a9ae703747cafb90e29669a9e377467251252258",
    TABLES[guard.CONT]: "fd6f68f7b0bc50d03289129d53d54d11b8c27ea7d76f03a555d1e21352ded10f",
    DELTA: "45b0a9c233dd0c77f1d787c679a93e8b661118eddd3b8f2ecb7412c3004e9f5b",
}
SCRIPTS = "ef941e06dcc0d0d71a7a7f5267fbcdefe681bd13597f3734066a7b022c764494"
EXPORTS = {
    guard.GUARD: "786bcd33b6c674987e62de9e2d78d818be78cb2a767f3819976250da7128028c",
    guard.CONT: "be072eeba8da0a4a266c21053331c4472e725f6f6c007bfd1446b626af122d77",
}

if __name__ == "__main__":
    prior.check_release(guard, AUDIT, TABLES, HASHES, SCRIPTS, EXPORTS, DELTA, guard.STEMS)
