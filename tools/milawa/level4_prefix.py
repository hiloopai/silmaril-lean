"""Stage the exact audited #6137 Level 4 inputs for the opt-in Lean replay."""

from hashlib import sha256
from pathlib import Path
import re

from reconstruction import manifest_table, stage_file

STREAMS = {
    "through-level4-literal.events": "1f4d4a03f1bb323d2a29c511d739ecf14f3c0e638f1771b2a35b74c8f83372e5",
    "through-level4-restored.events": "32b28e2a129dccc56d27044e0eae7979203f5b6e8baeb5025c105e1f1de85b35",
}
LEVEL4_MANIFEST_SHA256 = "8eabd58ce841d34a47c004db63ac9153c6d6e6423339f45d3b41b58adf1f6796"
SECOND_SWITCH_SHA256 = "1a57eeae63ddbd12de28cc951d8f39112717114a2812e171b405acdb02717f29"
REPAIRS = (5722, 5723)
READER = re.compile(rb' "(Proofs/(?:level4|level4-reconstructed)/[^"\\]+)"\)\n$')


def read_checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{path}: expected SHA-256 {expected}")
    return data


def load(audit):
    """Validate complete source streams, their exact changes, and the file manifest."""
    literal, repaired = (read_checked(audit / name, digest).splitlines(keepends=True)
                         for name, digest in STREAMS.items())
    if len(literal) != 6823 or len(repaired) != 6823:
        raise ValueError("expected the complete literal and repaired stream")
    changes = tuple(i for i, (a, b) in enumerate(zip(literal, repaired), 1) if a != b)
    if changes != REPAIRS or any(
            literal[i - 1].replace(b'"Proofs/level4/', b'"Proofs/level4-reconstructed/')
            != repaired[i - 1] for i in changes):
        raise ValueError("unexpected differences between literal and repaired streams")
    if sha256(b"".join(repaired[:5658])).hexdigest() != SECOND_SWITCH_SHA256:
        raise ValueError("repaired stream has a different predecessor")
    files = manifest_table(read_checked(audit / "level4-present.tsv", LEVEL4_MANIFEST_SHA256))
    return literal, repaired, files


def stage_level4(milawa, audit, work, through):
    literal, repaired, files = load(audit)
    for i in REPAIRS:
        name = READER.search(literal[i - 1])[1].decode("ascii")
        missing = milawa / name
        if missing.exists() or missing.is_symlink():
            raise ValueError(f"unexpected file at the known absent literal path {name}")
    stage_file(milawa, files, "Proofs/level4.events")
    records = []
    for line in repaired[5658:through]:
        match = READER.search(line)
        if match is None:
            raise ValueError("expected a Level 4 DEFINE or VERIFY with a pinned proof path")
        name = match[1].decode("ascii")
        root = audit if name.startswith("Proofs/level4-reconstructed/") else milawa
        data = stage_file(root, files, name)
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        records.append((line, name))
    return records, files
