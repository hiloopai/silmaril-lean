"""Regenerate the scoped exporter graph and check the Lean wire fixture."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
EXPORT_ELF = ROOT / "corpus/elf/sqlite/x86_64/libsqlite3.so"
LEAN_ELF = ROOT / "corpus/variants/sqlite/3.54.1/default/x86_64/O2/unstripped/libsqlite3.so"
FIXTURE = ROOT / "Silmaril/Elf/Corpus/SqliteOneByteVarint/DaslJoin/WireFixture.lean"


def fixture_bytes():
    source = FIXTURE.read_text(encoding="utf-8")
    match = re.search(r"def exportWire : ByteArray := ⟨#\[([^\]]+)\]⟩", source)
    if match is None:
        raise ValueError("missing exportWire literal")
    return bytes(int(literal, 16) for literal in match[1].split(","))


def main(exporter, codec):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        subprocess.run([exporter, EXPORT_ELF, work / "export"], check=True)
        json_path = work / "export/one-byte-varint.json"
        graph = json.loads(json_path.read_text(encoding="utf-8"))
        _, (provenance, _, sites) = graph
        expected_digest, _, _ = provenance

        artifact = LEAN_ELF.read_bytes()
        if artifact != EXPORT_ELF.read_bytes() or sha256(artifact).hexdigest() != expected_digest:
            raise ValueError("exporter and Lean ELF identities differ")

        wire = work / "regenerated.dasl"
        subprocess.run([codec, "encode", json_path, wire], check=True)
        if wire.read_bytes() != fixture_bytes():
            raise ValueError("regenerated canonical DASL differs from the Lean literal")
        subprocess.run([codec, "verify", json_path, wire], check=True)

        wrong_scope = deepcopy(graph)
        wrong_scope[1][0][2] += "-wrong"
        wrong_target = deepcopy(graph)
        wrong_target[1][2][0][4] = [sites[0][0]]
        for name, mutated in [("scope", wrong_scope), ("target", wrong_target)]:
            altered_json = work / f"wrong-{name}.json"
            altered_wire = work / f"wrong-{name}.dasl"
            altered_json.write_text(json.dumps(mutated), encoding="utf-8")
            subprocess.run([codec, "encode", altered_json, altered_wire], check=True)
            rejected = subprocess.run(
                [codec, "verify", json_path, altered_wire], capture_output=True, text=True,
            )
            if rejected.returncode == 0 or "decoded call graph differs" not in rejected.stderr:
                raise ValueError(f"expected a decoded graph mismatch for wrong {name}")

        print(f"Regenerated graph matches Lean wire fixture ({sha256(wire.read_bytes()).hexdigest()})")
        print(f"ELF identities match ({expected_digest}). Wrong scope and wrong target rejected.")


if __name__ == "__main__":
    main(*sys.argv[1:])
