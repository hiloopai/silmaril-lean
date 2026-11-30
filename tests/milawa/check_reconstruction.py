"""Exercise artifact staging with authored fixtures and explicit digest mutations."""

import hashlib
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
stage_prefix = runpy.run_path(str(ROOT / "tools/milawa/reconstruction.py"))["stage_prefix"]


def check():
    first = b'(VERIFY FIRST (PEQUAL* X X) "Proofs/p1.proof")\n'
    second = b'(DEFINE F (X) X 0 NIL "Proofs/p2.proof")\n'
    third = b'(SKOLEM G X () X)\n'
    switch = b'(SWITCH LEVEL2.PROOFP)\n'
    successor = b'(VERIFY NEXT (PEQUAL* X X) "Proofs/p1.proof")\n'
    source = {
        "Proofs/utilities.events": first + second + b'(FINISH "utilities")\n',
        "Proofs/logic.events": third + b'(FINISH "logic")\n',
        "Proofs/level2.events": switch + b'(FINISH "level2")\n',
        "Proofs/level3.events": successor + b'(FINISH "level3")\n',
        "Proofs/p1.proof": b'(AXIOM (PEQUAL* X X))\n',
        "Proofs/p2.proof": b'()\n',
    }
    manifest = "".join(
        f"{hashlib.sha256(data).hexdigest()}\t{len(data)}\t{name}\n"
        for name, data in source.items()
    ).encode("ascii")

    with TemporaryDirectory() as scratch:
        root, complete, corrupt, missing = (Path(scratch) / name for name in
                                             ("source", "complete", "corrupt", "missing"))
        for directory in (root / "Proofs", complete, corrupt, missing):
            directory.mkdir(parents=True)
        for name, data in source.items():
            (root / name).write_bytes(data)
        records, _, blocked = stage_prefix(root, manifest, complete, 3)
        assert [record for record, _ in records] == [first, second, third] and blocked is None
        assert (complete / "history.events").read_bytes() == first + second + third
        assert (complete / "Proofs/p1.proof").read_bytes() == source["Proofs/p1.proof"]
        extended = Path(scratch) / "extended"
        extended.mkdir()
        records, _, blocked = stage_prefix(
            root, manifest, extended, 5, ("utilities", "logic", "level2", "level3"))
        expected = [first, second, third, switch, successor]
        assert [record for record, _ in records] == expected and blocked is None
        assert (extended / "history.events").read_bytes() == b"".join(expected)
        (root / "Proofs/p2.proof").write_bytes(b'T \n')
        records, _, blocked = stage_prefix(root, manifest, corrupt, 3)
        assert [record for record, _ in records] == [first]
        assert "event 2 DEFINE F" in blocked
        assert hashlib.sha256(second).hexdigest() in blocked
        assert hashlib.sha256(source["Proofs/p2.proof"]).hexdigest() in blocked
        assert (corrupt / "history.events").read_bytes() == first
        assert not (corrupt / "Proofs/p2.proof").exists()
        (root / "Proofs/p2.proof").write_bytes(source["Proofs/p2.proof"])
        (root / "Proofs/logic.events").unlink()
        records, _, blocked = stage_prefix(root, manifest, missing, 3)
        assert [record for record, _ in records] == [first, second]
        assert "before event 3: Proofs/logic.events" in blocked
        assert hashlib.sha256(source["Proofs/logic.events"]).hexdigest() in blocked


if __name__ == "__main__":
    check()
