"""Compare shared finite scientific fields and deliberate CPython differences."""

from pathlib import Path
import sys


def main(fixtures):
    finite = (fixtures / "finite.star").read_text(encoding="utf-8")
    for name in ("zeros", "extremes", "ties", "carry", "coerce", "at_cap"):
        line = next(line for line in finite.splitlines() if line.startswith(f"{name} = "))
        env = {}
        exec(line, {}, env)
        assert env[name].encode("utf-8") == (fixtures / f"finite.{name}.bytes").read_bytes(), name
    for field, spellings in (("%e", ("inf", "-inf", "nan")), ("%E", ("INF", "-INF", "NAN"))):
        assert tuple(field % float(x) for x in ("inf", "-inf", "nan")) == spellings
        assert field % True in ("1.000000e+00", "1.000000E+00")
        overflow = (1 << 1024) - (1 << 970)
        for value in (overflow, -overflow, 1 << 1100, -(1 << 1100)):
            try:
                field % value
            except OverflowError:
                pass
            else:
                raise AssertionError((field, value, "expected OverflowError"))
    assert "%+10.2E" % 1.25 == " +1.25E+00"
    print(f"CPython {sys.version.split()[0]}: finite defaults and distinguishing controls passed")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
