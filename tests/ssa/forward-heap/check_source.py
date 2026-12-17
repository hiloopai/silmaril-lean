"""Check Neel Krishnaswami's revised SC relation and heap proof at both pins."""

from importlib import import_module
from pathlib import Path

import product

step = import_module("forward-step.check_source")
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = product.step.DOC / "delta-forward-heap.tsv"
TABLES = {p: product.step.DOC / f"forward-heap-{p[:8]}-names.tsv" for p in product.GROUP}
HASHES = {
    **{p: step.HASHES[p] for p in product.HISTORY},
    DELTA: "ec7fe4b144f68c2ff792e09416ff3caa7692e7ab3ff3743bcffaab86a6f747e2",
    TABLES[product.PRODUCT]: "742ae280bb174dbed46c439f2b415641c26835e2f5718fba8831d7c19f453490",
    TABLES[product.HEAP]: "3489b986796feca8368f813dc517da4332d937e6d1bfb7103e06ac792def3c2f",
}
SCRIPTS = "94a1b171fb3bc3f3f316e1e483a3ae745b4d3605cb15dcda859a8a15e537e32d"
EXPORTS = {
    product.PRODUCT: "f83b613a197b26f1674ffbd882d28ef6a9d68f1cf6a9edc0869bc43a4730146b",
    product.HEAP: "bdb93f7bba731f320016ff8640ea9532fc0922cdb1257914113d9c907258ca58",
}

if __name__ == "__main__":
    step.check_release(product, AUDIT, TABLES, HASHES, SCRIPTS, EXPORTS, DELTA, product.STEMS)
