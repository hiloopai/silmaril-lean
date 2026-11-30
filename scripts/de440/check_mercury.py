#!/usr/bin/env python3
"""Check the DE440 Mercury witness from external JPL ASCII inputs."""
import argparse
import hashlib
from fractions import Fraction
from pathlib import Path
import subprocess
import tempfile


def pinned_text(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"{path} differs from the pinned ASCII input")
    return raw.decode("ascii")


def group(header, number):
    return header.split(f"GROUP   {number}", 1)[1].split("GROUP", 1)[0]


def rational(token):
    return Fraction(token.replace("D", "E"))


def lean_number(value):
    return f"({value.numerator} / {value.denominator} : ℚ)"


def find_record(block):
    lines = iter(block.splitlines())
    for intro in lines:
        if not intro.strip():
            continue
        number, count = map(int, intro.split())
        words = [word for _ in range((count + 2) // 3) for word in next(lines).split()]
        if number == 980:
            if count != 1018 or len(words) < count or any(rational(w) for w in words[count:]):
                raise ValueError("unexpected record 980 word count or padding")
            return [rational(word) for word in words[:count]]
    raise ValueError("record 980 missing")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("header", "block", "testpo"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    header = pinned_text(
        args.header, "0f4636b663e6f00af9efa2b605ef23635489f56b23dd1a5e3821d3acc6ac3359"
    )
    words = find_record(pinned_text(
        args.block, "ed95a8eb19f2c833dfb118691956623d7a576db6b77513e599d604d79edb6375"
    ))
    testpo = pinned_text(
        args.testpo, "45084a7f406b8e41032e7d99dd8042d4df97a9f752a68c06d1a27af16693429f"
    )
    names = group(header, 1040).split()[1:]
    values = group(header, 1041).split()[1:]
    au = rational(values[names.index("AU")])
    first_word, count, subintervals = [
        int(line.split()[0]) for line in group(header, 1050).splitlines() if line.strip()
    ]
    jd, ref = next(
        (rational(fields[2]), rational(fields[-1]))
        for line in testpo.splitlines()
        if (fields := line.split())[:6] == ["440", "1635.11.01", "2318535.5", "1", "12", "3"]
    )
    entries = ",\n  ".join(lean_number(word) for word in words)
    witness = f"""module
import Silmaril.Science.Astronomy.Ephemeris.DE440.Defs
meta import Silmaril.Science.Astronomy.Ephemeris.DE440.Defs

open Silmaril.Science.Astronomy.Ephemeris.DE440

private def mercuryRecord : Record := ⟨#[
  {entries}]⟩
private def date : TDBJulianDate := ⟨{lean_number(jd)}⟩

#guard header.asciiAuKm = {lean_number(au)}
#guard PositionSeries.mercury.layout.firstWord = {first_word}
#guard PositionSeries.mercury.layout.coefficientsPerComponent = {count}
#guard PositionSeries.mercury.layout.subintervals = {subintervals}
#guard (mercuryRecord.select? .mercury date).map (fun s => (s.index.val, s.argument))
  = some (2, 3 / 4)
#guard match mercuryRecord.component? .mercury 2 date with
  | some km => |km / header.asciiAuKm - {lean_number(ref)}| ≤ (1 / 10^14 : ℚ)
  | none => False
"""
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "Mercury.lean"
        path.write_text(witness, encoding="utf-8")
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", str(path)],
            check=True,
        )
    print("DE440 record 980, Mercury z: subinterval 2 and |delta| <= 1e-14 AU")


if __name__ == "__main__":
    main()
