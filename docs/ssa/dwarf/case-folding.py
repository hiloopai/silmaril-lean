"""Check the Lean range data against a local Unicode 9.0.0 CaseFolding.txt."""
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SHA256 = "37d40cf8c2c35637f4a04e746814e1fc4eb764c272bed9238a87ee96a4866857"


def check(data):
    assert hashlib.sha256(data).hexdigest() == SHA256, "expected Unicode 9.0.0"
    expected = {}
    for row in data.decode("utf-8").splitlines():
        if not row or row.startswith("#"):
            continue
        start, status, end, _ = row.split(";")
        if status.strip() in ("C", "S"):
            expected[int(start, 16)] = int(end, 16)
    expected.update({0x130: 0x69, 0x131: 0x69})

    table = ROOT / "Silmaril/Dwarf/Names/Folding/Ranges.lean"
    raw = table.read_text().split("def ranges : List Range := [")[1].split("]")[0]
    actual = {}
    for line in raw.strip().splitlines():
        row = re.fullmatch(r"\s*⟨(0x[0-9a-f]+), (0x[0-9a-f]+), ([12]), (0x[0-9a-f]+)⟩,?", line)
        assert row, line
        first, last, stride, dest = (int(s, 0) for s in row.groups())
        for k in range(first, last + 1, stride):
            assert k not in actual
            actual[k] = dest + k - first
    assert actual == expected
    print(f"Matched all {len(expected)} DWARF simple mappings.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_bytes())
