"""Stage the pinned #6258 Level 5 source records under the Level 4 checker."""

from hashlib import sha256
from pathlib import Path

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


SWITCH = "6fc27492d70cc0a8be7eb4b6b7dce77dd4c18a61c1a1a6424047e2c4bbeef6f4"
FIDELITY_PROOF = "3ad43213a0fde654e90f7258778177870c1be947e887ee2fdf15ba7db5a08870"
CONTROL = "18382f67d72a65c122f9a326510b9c6ff4063e8f5c502d0e1c3d130442c48d9c"
CONTROL_PROOF = "e9fc6adf9ae5d716f23c6d162f05ff9ec261ef041fce64929301fb2b5e7bbac1"
CONTROL_PATH = "Proofs/nullary-lambda-congruence-control.proof"


def stage_fourth_switch(audit, work, records):
    """Verify the three reference tails and stage the identical successor-only appeal."""
    commands = [command for command, _ in records]
    repaired = read_checked(audit / "through-level5.events", REPAIRED).splitlines(keepends=True)
    switch = repaired[-1]
    if commands != repaired[:-1] or sha256(switch).hexdigest() != SWITCH:
        raise ValueError("expected the exact repaired predecessor and SWITCH at 8099")

    read_checked(work / records[-1][1], FIDELITY_PROOF)
    control = read_checked(audit / "level5-control.events", CONTROL)
    proof = read_checked(audit / CONTROL_PATH, CONTROL_PROOF)
    variants = (
        ("level5-missing-fidelity.events", commands[:-1] + [switch],
         "8101d76fcef07161353d07ee9ffce8700fdd853a39167fc762c77e7a4ac8b7d2"),
        ("level5-predecessor-control.events", commands + [control],
         "6582970371c15cbf414ff11cb0abfefd2d83888d2c913d57db209cb7c6959b4b"),
        ("level5-positive.events", repaired + [control],
         "98efdda6aeb749c8892e2d2a7a49ae865e653d3c6e6ea7f2265d26e1ebf9d7b0"),
    )
    for name, lines, digest in variants:
        if b"".join(lines) != read_checked(audit / name, digest):
            raise ValueError(f"{name}: unexpected Level 5 control stream")

    pins = []
    for row in Path(__file__).with_name("level5-definitions.tsv").read_text().splitlines():
        index, name, digest = row.split("\t")
        command = commands[int(index) - 1]
        if not command.startswith(f"(DEFINE {name} ".encode("ascii")) or sha256(command).hexdigest() != digest:
            raise ValueError(f"event {index}: expected pinned DEFINE {name}")
        pins.append(command)
    (work / "level5-definitions.events").write_bytes(b"".join(pins))
    (work / "level5-control.events").write_bytes(control)
    (work / CONTROL_PATH).write_bytes(proof)
    return switch, None
