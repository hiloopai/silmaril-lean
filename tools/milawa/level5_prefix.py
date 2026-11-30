"""Stage the pinned #6258 Level 5 source records under the Level 4 checker."""

from hashlib import sha256

from level4_prefix import REPAIRS, STREAMS, read_checked
from reconstruction import PROOF_PATH, event_receipt, manifest_table, stage_file


REPAIRED = "1d2a817aadb15fe3b06dd36c9ac4c4ec74332e04977d80ce9f7c3eb7ad13472d"
LITERAL = "13b8fb713a06e00779c2ab1c66cad946c99474a624d32a26c5694445730bc9dd"
MANIFEST = "05fe606071790c71c7809e5366d7dd9abac638598419d46ddb30e7784f4a35c2"
FIDELITY = "1c791dc33190c4e699014c5efd48d7c02f68366dfd149a239b1e001afeb98fe2"


def stage_level5(milawa, audit, work, prefix, through):
    if not 6824 <= through <= 8098:
        raise ValueError("expected a Level 5 predecessor boundary in 6824..8098")
    repaired = read_checked(audit / "through-level5.events", REPAIRED).splitlines(keepends=True)
    literal = read_checked(audit / "through-level5-literal.events", LITERAL).splitlines(keepends=True)
    if len(repaired) != 8099 or len(literal) != 8099 or repaired[-1] != b"(SWITCH LEVEL5.PROOFP)\n":
        raise ValueError("expected the complete Level 5 reference export")
    if tuple(i for i, (a, b) in enumerate(zip(repaired, literal), 1) if a != b) != REPAIRS:
        raise ValueError("expected the two explicit Level 4 path repairs only")
    if (prefix != repaired[:6823] or
            sha256(b"".join(prefix)).hexdigest() != STREAMS["through-level4-restored.events"]):
        raise ValueError("expected the exact Level 4 successor history from #6137")
    if sha256(repaired[-2]).hexdigest() != FIDELITY:
        raise ValueError("expected the exact fidelity VERIFY at 8098")
    files = manifest_table(read_checked(audit / "level5-manifest.tsv", MANIFEST))
    raw = stage_file(milawa, files, "Proofs/level5.events")
    raw_records = [line for line in raw.splitlines() if line.strip()]
    if raw_records != [line.rstrip(b"\n") for line in repaired[6823:]] + [b'(FINISH "level5")']:
        raise ValueError("raw Level 5 index disagrees with the pinned suffix")
    records = []
    for index, line in enumerate(repaired[6823:through], 6824):
        match = PROOF_PATH.search(line)
        if match is None or not line.startswith((b"(DEFINE ", b"(VERIFY ")):
            raise ValueError(f"event {index}: expected a Level 5 proof path")
        name = match[1].decode("ascii")
        if not name.startswith("Proofs/level5/") or (milawa / name).resolve() != milawa / name:
            raise ValueError(f"event {index}: unexpected or redirected proof path {name}")
        try:
            data = stage_file(milawa, files, name)
        except (KeyError, OSError, ValueError) as error:
            raise ValueError(f"{event_receipt(index, line, name, files)}: {error}") from error
        target = work / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        records.append((line, name))
    return records, files
