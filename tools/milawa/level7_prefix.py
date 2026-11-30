"""Stage the audited original Level 7 suffix and its untrusted Level 6 recipes."""

from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

from level4_prefix import REPAIRS, read_checked
from level6_prefix import REPAIRED as THROUGH_LEVEL6
from reconstruction import PROOF_PATH, event_receipt, manifest_table, stage_file


HERE = Path(__file__).resolve().parent
REFERENCE = "b76e1353988e618d4d1622fb9a38fac44a1292d6"
FIRST, FIDELITY = 8558, 9389
SWITCH = "1c5e24066ede1cf11a0ced86c9f3baa9544189debb696232bfac8ff91711a822"
FIDELITY_COMMAND = "76a81d90207c6e13bd7add8ae10455def110f41273aabb46c88d3e28779822ca"
FIDELITY_PROOF = "d546a49240ea5fa1adc97ab505d1a52e2578bb59974f390b7ea44450f55f94b7"
CONTROL_COMMAND = "648a1e458cf649c7a3380488f633fe7bae37e25071586dc7a96b743abd3c5f28"
CONTROL_PROOF = "448a79dfacf9c5c04d9029123768c02f2871b1b84cdbbd5a3a43f31842a50f4c"
CONTROL_PATH = "Proofs/split-control.proof"
POSITIVE = "3c2bddb166014b544e1f76802840176f83ffe0ebb39f77a2abbfe49b379c3c23"
DEFINITIONS = "9cbb8f2ffe6e156992c63270d214703c3155da7feb5c71806f0c06dc62b0e1c1"
STAGE = "ebfdbb74d59620a4b85d630ac8e0d6ca8f2e08b116a3df8701438e598200e0ac"
REPAIRED = "766b5f7440028227454b75b93931f301ac5abbd5bf3123822112d6db6698c6c6"
LITERAL = "8ea9db870b8e941277292dc63ef43403a363c4972d1960dbbf45285ba8c4ac43"
MANIFEST = "00c042bbfbf324f01fd5348bd2978ec434c76b3071a5ef4a3c3d5b8112a29e0c"
RUNTIME_PINS = (
    ("/usr/bin/sbcl", "9dd606aa1760cf6d940b0950982794a08ec085c255a8bfcca286276d39c4687b"),
    ("/usr/lib/sbcl/sbcl.core", "236ed9d0eb97935eabb30ae74633141c0fb160dea94cbc367aa1df85198ccf38"),
)
SOURCE_PINS = (
    ("ACL2/bootstrap/level5/level5.lisp", "f43f63cb970d77dae0b9e6a8d4229282f0e7e72212a07bb449c8594bc8aab956"),
    ("ACL2/bootstrap/level6/make-image.lsp", "c8af6c3ada429b23e8e3a19634280a96d9f3e18d38f226ccb81a48371184836f"),
    ("ACL2/clauses/aux-limsplit.lisp", "277cc96c8023392567be8d2fe40c80f63d7afc95db6d68cf871244e5b09613f4"),
    ("ACL2/clauses/aux-limsplit-bldr.lisp", "978d8fa6326d076ca0b6e8c8f70b4c1d599126f9bee2bb89c727f7672e769649"),
    ("ACL2/clauses/if-lifting/factor.lisp", "e78363ddd26305fdf72ee8ee00ab0d5d3377bee29511ca022c5318a096884156"),
    ("ACL2/clauses/if-lifting/factor-bldr.lisp", "7d6df439778aaa499e4ac17205713d14827cd9811c72202ce4aaf3d2fedbc878"),
    ("ACL2/interface/read-file-raw.lsp", "9cc54a37f0c337fec98666776c000da1891b5359044ec2094e778e35ef89b60b"),
    ("ACL2/interface/compact-write-file.lisp", "d15a73763690d64d5e43b14fd2323703956e944b1d2dc0df4750dd5c7fb3a4dc"),
    ("ACL2/levels/level6.lisp", "ae5699551972d48b92fa47176ec5b0bcc35b3858d8dff473a80ffa97ec913250"),
)


def stage_level7(milawa, audit, work, prefix, through, first=FIRST):
    if not FIRST <= first <= through <= FIDELITY:
        raise ValueError("expected a Level 7 predecessor range within 8558..9389")
    if len(prefix) != FIRST - 1 or sha256(b"".join(prefix)).hexdigest() != THROUGH_LEVEL6:
        raise ValueError("expected the exact Level 6 history through SWITCH 8557")
    repaired = read_checked(audit / "through-level7.events", REPAIRED).splitlines(keepends=True)
    literal = read_checked(audit / "through-level7-literal.events", LITERAL).splitlines(keepends=True)
    stage = read_checked(audit / "level7-stage.events", STAGE).splitlines(keepends=True)
    if len(repaired) != 9390 or len(literal) != 9390 or repaired != prefix + stage:
        raise ValueError(f"expected the exact Level 7 source ordering at {REFERENCE}")
    if tuple(i for i, (a, b) in enumerate(zip(repaired, literal), 1) if a != b) != REPAIRS:
        raise ValueError("expected exactly the two explicit Level 4 path repairs")
    files = manifest_table(read_checked(audit / "level7-manifest.tsv", MANIFEST))
    index_path = milawa / "Proofs/level7.events"
    if index_path.resolve() != index_path:
        raise ValueError("unexpected redirected Level 7 source index")
    raw = stage_file(milawa, files, "Proofs/level7.events")
    if [line for line in raw.splitlines() if line.strip()] != (
            [line.rstrip(b"\n") for line in stage] + [b'(FINISH "level7")']):
        raise ValueError("raw Level 7 index disagrees with the pinned suffix")
    records = []
    for index, line in enumerate(repaired[first - 1:through], first):
        match = PROOF_PATH.search(line)
        if match is None or not line.startswith((b"(DEFINE ", b"(VERIFY ")):
            raise ValueError(f"event {index}: expected a Level 7 proof path")
        path = match[1].decode("ascii")
        if not path.startswith("Proofs/level7/") or (milawa / path).resolve() != milawa / path:
            raise ValueError(f"event {index}: unexpected or redirected proof path {path}")
        try:
            data = stage_file(milawa, files, path)
        except (KeyError, OSError, ValueError) as error:
            raise ValueError(f"{event_receipt(index, line, path, files)}: {error}") from error
        target = work / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        records.append((line, path))
    (work / "level7-range.events").write_bytes(b"".join(line for line, _ in records))
    return records, files


def generate_recipes(milawa, work, first, through):
    for name, digest in RUNTIME_PINS:
        read_checked(Path(name), digest)
    for name, digest in SOURCE_PINS:
        read_checked(milawa / name, digest)
    acl2 = milawa / "ACL2"
    env = {**os.environ, "SILMARIL_LEVEL7_WORK": str(work.resolve()) + "/",
           "SILMARIL_LEVEL7_FIRST": str(first), "LC_ALL": "C",
           "SBCL_USER_ARGS": "--dynamic-space-size 4096 --control-stack-size 128"}
    with (HERE / "level6-recipes.lsp").open("rb") as source:
        log = work / "level6-recipes.log"
        with log.open("wb") as output:
            status = subprocess.run([str(acl2 / "acl2-images/level6-symmetry")],
                                    cwd=acl2 / "bootstrap/level6", env=env, stdin=source,
                                    stdout=output, stderr=subprocess.STDOUT, check=False)
    text = log.read_text(encoding="utf-8", errors="replace")
    actual = [int(n) for n in re.findall(r"^RECIPES (\d+) \d+ \d+ \d+$", text, re.M)]
    if (status.returncode != 44 or actual != list(range(first, through + 1))
            or "SILMARIL-LEVEL6-RECIPES-COMPLETE" not in text):
        raise ValueError(f"Level 6 recipe generation stopped after {actual[-1:]}, see {log}")


def stage_sixth_switch(audit, work, records):
    """Pin the exact DEFINE commands, fidelity, switch and isolated control."""
    history = read_checked(audit / "through-level7.events", REPAIRED).splitlines(keepends=True)
    commands = [command for command, _ in records]
    switch = history[-1]
    if commands != history[:-1] or sha256(switch).hexdigest() != SWITCH:
        raise ValueError("expected the exact repaired predecessor and SWITCH at 9390")
    if sha256(commands[-1]).hexdigest() != FIDELITY_COMMAND:
        raise ValueError("expected the exact Level 7 fidelity command at 9389")
    read_checked(work / records[-1][1], FIDELITY_PROOF)
    control = read_checked(audit / "level7-control.events", CONTROL_COMMAND)
    proof = read_checked(audit / CONTROL_PATH, CONTROL_PROOF)
    if b"".join(history) + control != read_checked(audit / "level7-positive.events", POSITIVE):
        raise ValueError("expected the audited Level 7 positive and exact control")
    pins = []
    for row in read_checked(HERE / "level7-definitions.tsv", DEFINITIONS).decode("ascii").splitlines():
        number, name, digest = row.split("\t")
        command = commands[int(number) - 1]
        if not command.startswith(f"(DEFINE {name} ".encode("ascii")) or sha256(command).hexdigest() != digest:
            raise ValueError(f"event {number}: expected pinned DEFINE {name}")
        pins.append(command)
    (work / CONTROL_PATH).write_bytes(proof)
    (work / "level7-control.events").write_bytes(control)
    (work / "level7-definitions.events").write_bytes(b"".join(pins))
    return switch, None
