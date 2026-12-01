"""Stage the pinned original #6639 prefix and untrusted Level 7 split recipes."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

from level4_prefix import REPAIRS, read_checked
from level7_prefix import REPAIRED as THROUGH_LEVEL7, RUNTIME_PINS
from reconstruction import PROOF_PATH, manifest_table, stage_file


HERE = Path(__file__).resolve().parent
FIRST, FIDELITY = 9391, 10628
REPAIRED = "c56d0b3ccebaa4c9e375863bfca230b6fec3fdf44847cdb7ab7db42616fbe889"
LITERAL = "4104bf83cef7d070d188626232122429479bfef45b18f2f811e4c4e69eeab6f7"
STAGE = "bb535eea29bc8184f7d2d322cfea261ab2e259097de5985bf005644e6b6a1d1b"
INDEX = "d28fe3051a5fe2e72d89f47ebac7f424ef08d0842ce8a54de1d0b033d749e111"
MANIFEST = "7fb3c4202323bcada0313125fdad24399689195907f03ab2bc986a7feb03a30d"
SOURCE_PINS = (
    ("ACL2/bootstrap/level5/level5.lisp", "f43f63cb970d77dae0b9e6a8d4229282f0e7e72212a07bb449c8594bc8aab956"),
    ("ACL2/bootstrap/level6/make-image.lsp", "c8af6c3ada429b23e8e3a19634280a96d9f3e18d38f226ccb81a48371184836f"),
    ("ACL2/levels/level7.lisp", "540284f2856a602b5fc65c5e7bd9b8b23d4247eb5690f7cc10fb633c27d84068"),
    ("ACL2/interface/compact-write-file.lisp", "d15a73763690d64d5e43b14fd2323703956e944b1d2dc0df4750dd5c7fb3a4dc"),
    ("ACL2/interface/read-file-raw.lsp", "9cc54a37f0c337fec98666776c000da1891b5359044ec2094e778e35ef89b60b"),
    ("ACL2/utilities/primitives.lisp", "1426a36487cd759752a6dcb3bd75a8f960eba8c1f6d556ad9b5592917ffceb85"),
)


def stage_level8(milawa, audit, work, prefix, through):
    if not FIRST <= through <= FIDELITY:
        raise ValueError("expected an original Level 8 prefix ending in 9391..10628")
    if len(prefix) != FIRST - 1 or sha256(b"".join(prefix)).hexdigest() != THROUGH_LEVEL7:
        raise ValueError("expected the exact predecessor through SWITCH 9390")
    repaired = read_checked(audit / "through-level8.events", REPAIRED).splitlines(keepends=True)
    literal = read_checked(audit / "through-level8-literal.events", LITERAL).splitlines(keepends=True)
    stage = read_checked(audit / "level8-stage.events", STAGE).splitlines(keepends=True)
    if len(repaired) != FIDELITY + 1 or len(literal) != len(repaired) or repaired != prefix + stage:
        raise ValueError("unexpected #6639 command ordering")
    if tuple(i for i, pair in enumerate(zip(repaired, literal), 1) if pair[0] != pair[1]) != REPAIRS:
        raise ValueError("expected exactly the two explicit Level 4 repairs")
    table = manifest_table(read_checked(audit / "level8-manifest.tsv", MANIFEST))
    index_path = milawa / "Proofs/level8.events"
    if index_path.resolve() != index_path:
        raise ValueError("unexpected redirected Level 8 source index")
    index = read_checked(index_path, INDEX)
    if [line for line in index.splitlines() if line.strip()] != (
            [line.rstrip(b"\n") for line in stage] + [b'(FINISH "level8")']):
        raise ValueError("raw Level 8 index disagrees with the audited suffix")
    rows = []
    for event, command in enumerate(repaired[FIRST - 1:through], FIRST):
        match = PROOF_PATH.search(command)
        if not match or not command.startswith((b"(DEFINE ", b"(VERIFY ")):
            raise ValueError(f"event {event}: missing original proof reference")
        path = match[1].decode("ascii")
        source = milawa / path
        if not path.startswith("Proofs/level8/") or source.resolve() != source:
            raise ValueError(f"event {event}: unexpected or redirected proof path {path}")
        target = work / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(stage_file(milawa, table, path))
        rows.append((command, path))
    (work / "level8-range.events").write_bytes(b"".join(command for command, _ in rows))
    return rows, table


def generate_range(milawa, work, first, commands):
    acl2 = milawa / "ACL2"
    last = first + len(commands) - 1
    records = work / f"split-{first}-{last}.events"
    records.write_bytes(b"".join(commands))
    log = work / f"split-{first}-{last}.log"
    env = {**os.environ, "LC_ALL": "C", "SILMARIL_LEVEL8_WORK": str(work.resolve()) + "/",
           "SILMARIL_LEVEL8_FIRST": str(first), "SILMARIL_LEVEL8_RANGE": str(records.resolve()),
           "SBCL_USER_ARGS": "--dynamic-space-size 4096 --control-stack-size 128"}
    status = "wall cap"
    with (HERE / "level7-split-recipes.lsp").open("rb") as source, log.open("wb") as output:
        try:
            status = subprocess.run([str(acl2 / "acl2-images/level6-symmetry")],
                                    cwd=acl2 / "bootstrap/level6", env=env, stdin=source,
                                    stdout=output, stderr=subprocess.STDOUT, timeout=300, check=False).returncode
        except subprocess.TimeoutExpired:
            pass
    text = log.read_text(encoding="ascii", errors="replace")
    actual = [int(n) for n in re.findall(r"^SPLIT-RECIPES (\d+) \d+$", text, re.M)]
    if (status != 44 or actual != list(range(first, last + 1))
            or "SILMARIL-LEVEL8-RECIPES-COMPLETE" not in text):
        next_event = actual[-1] + 1 if actual else first
        raise ValueError(f"split recipe generation stopped at event {next_event} ({status})\n"
                         + "\n".join(text.splitlines()[-12:]))


def recipe_ranges(work, first, commands):
    # Large inputs get their own worker. The estimate affects scheduling only.
    batch, size = [], 0
    for command in commands:
        path = PROOF_PATH.search(command)[1].decode("ascii")
        weight = max(8192, (work / path).stat().st_size)
        if batch and size + weight > 1024**2:
            yield first, batch
            first += len(batch)
            batch, size = [], 0
        batch.append(command)
        size += weight
    if batch:
        yield first, batch


def generate_recipes(milawa, work, through, jobs=1, *, first=FIRST):
    for name, digest in RUNTIME_PINS:
        read_checked(Path(name), digest)
    for name, digest in SOURCE_PINS:
        read_checked(milawa / name, digest)
    commands = (work / "level8-range.events").read_bytes().splitlines(keepends=True)
    if not FIRST <= first <= through <= FIDELITY or len(commands) != through - FIRST + 1 or jobs < 1:
        raise ValueError("unexpected staged recipe generation range or job count")
    commands = commands[first - FIRST:]
    ranges = recipe_ranges(work, first, commands)
    if jobs == 1:
        for start, batch in ranges:
            generate_range(milawa, work, start, batch)
        return
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        runs = [pool.submit(generate_range, milawa, work, start, batch)
                for start, batch in ranges]
        for run in runs:
            run.result()
