"""Stage the audited #6402 Level 6 predecessor while Level 5 remains active."""

from hashlib import sha256

from level4_prefix import REPAIRS, read_checked
from level5_prefix import REPAIRED as THROUGH_LEVEL5
from reconstruction import PROOF_PATH, event_receipt, manifest_table, stage_file


REFERENCE = "4094f3f1e83b742565f24513033d95121b9467f4"
REPAIRED = "755dddaaea76925be60e9f2e1d3f3b5d73fe524022e78a0d329ecd79ce6f462d"
LITERAL = "5bdb226cba8ddec90c3356eb24de5c27888ce2f306b1d2b8ac840dbdbdf0dc58"
MANIFEST = "763ef19758624186ea62ca91f8e1d986d4015310c09bb0cf76c6c66a26d0a5f7"
FIDELITY = "47a6e63cb2840e94413013ee69ce8c6ef34a0b705aefb9a681e77edf417cb9d9"


def stage_level6(milawa, audit, work, prefix, through):
    if not 8100 <= through <= 8556:
        raise ValueError("expected a Level 6 predecessor boundary in 8100..8556")
    repaired = read_checked(audit / "through-level6.events", REPAIRED).splitlines(keepends=True)
    literal = read_checked(audit / "through-level6-literal.events", LITERAL).splitlines(keepends=True)
    if len(repaired) != 8557 or len(literal) != 8557 or repaired[-1] != b"(SWITCH LEVEL6.PROOFP)\n":
        raise ValueError(f"expected the complete Level 6 source export at {REFERENCE}")
    if tuple(i for i, (a, b) in enumerate(zip(repaired, literal), 1) if a != b) != REPAIRS:
        raise ValueError("expected exactly the two explicit Level 4 path repairs")
    if prefix != repaired[:8099] or sha256(b"".join(prefix)).hexdigest() != THROUGH_LEVEL5:
        raise ValueError("expected the exact Level 5 history from #6258")
    if sha256(repaired[-2]).hexdigest() != FIDELITY:
        raise ValueError("expected the exact fidelity VERIFY at 8556")
    files = manifest_table(read_checked(audit / "level6-manifest.tsv", MANIFEST))
    raw = stage_file(milawa, files, "Proofs/level6.events")
    if [line for line in raw.splitlines() if line.strip()] != (
            [line.rstrip(b"\n") for line in repaired[8099:]] + [b'(FINISH "level6")']):
        raise ValueError("raw Level 6 index disagrees with pinned suffix")
    records = []
    for index, line in enumerate(repaired[8099:through], 8100):
        match = PROOF_PATH.search(line)
        if match is None or not line.startswith((b"(DEFINE ", b"(VERIFY ")):
            raise ValueError(f"event {index}: expected a Level 6 proof path")
        path = match[1].decode("ascii")
        if not path.startswith("Proofs/level6/") or (milawa / path).resolve() != milawa / path:
            raise ValueError(f"event {index}: unexpected or redirected proof path {path}")
        try:
            data = stage_file(milawa, files, path)
        except (KeyError, OSError, ValueError) as error:
            raise ValueError(f"{event_receipt(index, line, path, files)}: {error}") from error
        target = work / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        records.append((line, path))
    return records, files
