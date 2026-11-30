"""Stage the audited #6402 Level 6 predecessor while Level 5 remains active."""

from hashlib import sha256
from pathlib import Path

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


SWITCH = "c5b21288450b2f386ca397c9d5eaf28cfe25695c7df204a9228fbfc3c8f09229"
FIDELITY_PROOF = "2c5e7529e33dfcce4a6dfb7e48bacd92cfc0f3e3874422734b9ba3df21bb2fcf"
CONTROL = "364f93b1e69e0f5a1cf2febfc089135b565f06de079b56413b39cf81a6b142af"
CONTROL_PROOF = "bba9c1d613838cf61500774e91d01b6bbda42ff746003a6805b934c4697cd286"
CONTROL_PATH = "Proofs/simple-split-control.proof"


def definition_pins(commands):
    pins = []
    for row in Path(__file__).with_name("level6-definitions.tsv").read_text().splitlines():
        number, name, digest = row.split("\t")
        command = commands[int(number) - 1]
        if not command.startswith(f"(DEFINE {name} ".encode("ascii")) or sha256(command).hexdigest() != digest:
            raise ValueError(f"event {number}: expected pinned DEFINE {name}")
        pins.append(command)
    return b"".join(pins)


def stage_fifth_switch(audit, work, records):
    """Stage exact Level 6 definitions and the three pinned reference tails."""
    commands = [command for command, _ in records]
    repaired = read_checked(audit / "through-level6.events", REPAIRED).splitlines(keepends=True)
    switch = repaired[-1]
    if commands != repaired[:-1] or sha256(switch).hexdigest() != SWITCH:
        raise ValueError("expected the exact repaired predecessor and SWITCH at 8557")
    read_checked(work / records[-1][1], FIDELITY_PROOF)
    control = read_checked(audit / "level6-control.events", CONTROL)
    proof = read_checked(audit / CONTROL_PATH, CONTROL_PROOF)
    variants = (
        ("level6-missing-fidelity.events", commands[:-1] + [switch],
         "a667a6454d08723a3b5616cc5be1c6de206d370496a6f5a6f30b5601e651f802"),
        ("level6-predecessor-control.events", commands + [control],
         "61a47510b1f25cda3c687d1b3952ac26a3987ed93afe534742d7f4feae777588"),
        ("level6-positive.events", repaired + [control],
         "d51dacc13bd14c679e0281d0a9b61c931514e18c2b4ebb110157d6a9f9ffa4f9"),
    )
    for name, lines, digest in variants:
        if b"".join(lines) != read_checked(audit / name, digest):
            raise ValueError(f"{name}: unexpected Level 6 control stream")

    target = work / CONTROL_PATH
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(proof)
    (work / "level6-control.events").write_bytes(control)
    (work / "level6-definitions.events").write_bytes(definition_pins(commands))
    return switch, None
