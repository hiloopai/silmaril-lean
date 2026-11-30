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
CUMULATIVE_MANIFEST_SHA256 = "a9a9aed9dbdbd958a1a323f7f7364c1fd58e0f8109e0a179c401c7cddae8ebc2"
SECOND_SWITCH_SHA256 = "1a57eeae63ddbd12de28cc951d8f39112717114a2812e171b405acdb02717f29"
REPAIRS = (5722, 5723)
READER = re.compile(rb' "(Proofs/(?:level4|level4-reconstructed)/[^"\\]+)"\)\n$')


def read_checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{path}: expected SHA-256 {expected}")
    return data


def level4_manifest(audit):
    try:
        return read_checked(audit / "level4-present.tsv", LEVEL4_MANIFEST_SHA256)
    except FileNotFoundError:
        # The reference audit emits one cumulative manifest. Its rows use the
        # same order and bytes as the separately published stage manifest.
        cumulative = read_checked(audit / "manifest.tsv", CUMULATIVE_MANIFEST_SHA256)
        stage = []
        for row in cumulative.splitlines(keepends=True):
            name = row.rstrip(b"\n").rsplit(b"\t", 1)[1]
            if name == b"Proofs/level4.events" or name.startswith(
                    (b"Proofs/level4/", b"Proofs/level4-reconstructed/")):
                stage.append(row)
        data = b"".join(stage)
        if sha256(data).hexdigest() != LEVEL4_MANIFEST_SHA256:
            raise ValueError("Level 4 rows differ from the pinned stage manifest")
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
    files = manifest_table(level4_manifest(audit))
    return literal, repaired, files


def stage_level4(milawa, audit, work, through):
    literal, repaired, files = load(audit)
    for i in REPAIRS:
        name = READER.search(literal[i - 1])[1].decode("ascii")
        missing = milawa / name
        if missing.exists() or missing.is_symlink():
            raise ValueError(f"unexpected file at the known absent literal path {name}")
    if through >= REPAIRS[0]:
        (work / "level4-literal-failure.events").write_bytes(literal[REPAIRS[0] - 1])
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


def stage_switch(audit, work, records):
    """Stage the pinned third switch, exact omission stream and shared control."""
    commands = [command for command, _ in records]
    _, repaired, _ = load(audit)
    if commands != repaired[:6822]:
        raise ValueError("the third switch requires the exact repaired predecessor")
    switch = repaired[-1]
    omitted = b"".join(repaired[:6821] + [switch])
    if omitted != read_checked(
            audit / "through-level4-missing-fidelity.events",
            "34d6b2590b48834c0cb00435dc1cda3d562f57027eb7edcd506f85378c29f88c"):
        raise ValueError("expected the reference stream omitting only the fidelity VERIFY")
    proof = "Proofs/standardize-negative-control.proof"
    control = read_checked(audit / "standardize-negative-control.events",
                           "12124008d3a432f35658cc542310685d6738e22523e723f5ac959918ede2d241")
    control_proof = read_checked(audit / proof,
                                 "22eac32f26dfc682f5c7fe0f3cc5a7ef638d8e11af967ef820ea6cd9d722d593")
    for name, stream, digest in (
        ("level4-predecessor-control.events", b"".join(commands) + control,
         "ccd5d566b54068feee7b9191936d346f95da48d6f10b94a02e42e72782d16443"),
        ("through-level4-restored-with-control.events", b"".join(repaired) + control,
         "be5b88ffb201d6e30c07a38c77235c70ef4bb81fa7debf8121398db44fe40b57"),
    ):
        if stream != read_checked(audit / name, digest):
            raise ValueError(f"unexpected reference control stream {name}")
    (work / proof).parent.mkdir(parents=True, exist_ok=True)
    (work / proof).write_bytes(control_proof)
    (work / "standardize-negative-control.events").write_bytes(control)
    pins = []
    for row in Path(__file__).with_name("level4-definitions.tsv").read_text().splitlines():
        event, name, digest = row.split("\t")
        command = commands[int(event) - 1]
        if not command.startswith(f"(DEFINE {name} ".encode("ascii")) or sha256(command).hexdigest() != digest:
            raise ValueError(f"event {event}: expected pinned DEFINE {name}")
        pins.append(command)
    (work / "level4-definitions.events").write_bytes(b"".join(pins))
    return switch, None
