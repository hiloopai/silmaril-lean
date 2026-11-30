"""Stage consecutive, individually hash-verified source events for the Lean admission driver."""

from hashlib import sha256
from pathlib import PurePosixPath
import re


STAGES = ("utilities", "logic", "level2")
PROOF_PATH = re.compile(rb' "(Proofs/[^"\\]+)"\)\s*$')


def manifest_table(data):
    table = {}
    for row in data.decode("ascii").splitlines():
        digest, size, name = row.split("\t")
        path = PurePosixPath(name)
        if path.as_posix() != name or path.parts[:1] != ("Proofs",) or ".." in path.parts or name in table:
            raise ValueError(f"invalid reference path {name!r}")
        table[name] = (int(size), digest)
    return table


def stage_file(root, table, name):
    path = (root / name).resolve(strict=True)
    if not path.is_relative_to(root / "Proofs") or not path.is_file():
        raise ValueError(f"invalid reconstruction path {name}")
    size, digest = table[name]
    with path.open("rb") as stream:
        data = stream.read(size + 1)
    if len(data) != size or sha256(data).hexdigest() != digest:
        raise ValueError(f"{name}: expected {size} bytes and SHA-256 {digest}")
    return data


def event_receipt(index, record, path, table):
    label = b" ".join(record.split(None, 2)[:2]).decode("ascii").lstrip("(")
    receipt = f"event {index} {label}, command SHA-256 {sha256(record).hexdigest()}"
    if path is not None and path in table:
        receipt += f", {path} SHA-256 {table[path][1]}"
    return receipt


def stage_prefix(root, data, destination, through, stages=STAGES):
    """Return the staged records and the first missing or invalid input, if any."""
    table = manifest_table(data)
    records = []
    staged = set()
    blocked = None
    for stage in stages:
        name = f"Proofs/{stage}.events"
        try:
            index_data = stage_file(root, table, name)
        except (KeyError, OSError, ValueError) as error:
            blocked = (f"before event {len(records) + 1}: {name}, "
                       f"expected SHA-256 {table[name][1]}: {error}")
            break
        lines = [line for line in index_data.splitlines(keepends=True) if line.strip()]
        if not lines or lines.pop().strip() != f'(FINISH "{stage}")'.encode("ascii"):
            raise ValueError(f"missing final FINISH in {name}")
        for record in lines:
            index = len(records) + 1
            path = None
            try:
                if record.startswith((b"(VERIFY ", b"(DEFINE ")):
                    match = PROOF_PATH.search(record)
                    if match is None:
                        raise ValueError("missing original proof path")
                    path = match[1].decode("ascii")
                    if path not in staged:
                        proof = stage_file(root, table, path)
                        target = destination / path
                        target.parent.mkdir(parents=True, exist_ok=True)
                        target.write_bytes(proof)
                        staged.add(path)
            except (KeyError, OSError, ValueError) as error:
                blocked = f"{event_receipt(index, record, path, table)}: {error}"
                break
            records.append((record, path))
            if index == through:
                break
        if blocked or len(records) == through:
            break
    if blocked is None and len(records) != through:
        blocked = f"end of indexes after event {len(records)}, expected event {through}"
    # Preserve every input record. Lean opens each independently scoped proof file.
    (destination / "history.events").write_bytes(b"".join(record for record, _ in records))
    return records, table, blocked
