"""Compare Neel Krishnaswami's SC step increment and its inherited contracts."""

from importlib import import_module
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import step

guard = import_module("forward-guard.check_source")
AUDIT = Path(__file__).resolve().with_name("Audit.lean")
DELTA = step.DOC / "delta-forward-step.tsv"
NAMES = step.DOC / "forward-step-15c66f83-names.tsv"
HASHES = {
    **{p: guard.HASHES[p] for p in step.HISTORY[:-1]},
    step.HISTORY[-1]: "0aeb601d17ca4157ff5192c56338baf23046871a80e660dadb6585c18867e4a1",
    DELTA: "50ba067b8b586743b4d81a6db796ed1bb4f1f1280282feae4cd039a483223b63",
    NAMES: "6e6608a38f14a139e3bda1ec97797d886430fe8274b0986cc87e36285a397217",
}
SCRIPTS = "c45161fc692ba570f7c2949667f6b65d058c1f90bd6f4e7b21de0954d488f736"
EXPORT = "df85b2b63a37454d3013cc746b541561539048f108058eac65ce9803a0fff126"


def check_release(adapter, *args):
    """Feed the shared exporter a uniform table without changing any pinned input."""
    with TemporaryDirectory() as tmp:
        expanded = Path(tmp) / "shown.tsv"
        expanded.write_bytes(step.table(list(step.prior_rows(step.SHOWN))))
        history = [expanded if p == step.SHOWN else p for p in adapter.HISTORY]
        release = SimpleNamespace(**{**vars(adapter), "HISTORY": history})
        guard.prior.check_release(release, *args)


if __name__ == "__main__":
    check_release(
        step, AUDIT, {step.PIN: NAMES}, HASHES, SCRIPTS, {step.PIN: EXPORT}, DELTA,
        {step.BASE: step.CONTRACTS, step.PIN: step.STEMS + step.CONTRACTS})
