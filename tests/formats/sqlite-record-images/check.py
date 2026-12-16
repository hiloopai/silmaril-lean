"""Compare the Lean record fixtures with local table-leaf payloads written by SQLite."""

from pathlib import Path
import re
import sqlite3
import tempfile


def varint(page, i):
    n = 0
    for _ in range(8):
        b = page[i]
        i += 1
        n = 128 * n + b % 128
        if b < 128:
            return n, i
    return 256 * n + page[i], i + 1


def payload(encoding, values, invalid_text=False):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "row.db"
        db = sqlite3.connect(path)
        db.execute("pragma page_size = 4096")
        db.execute(f"pragma encoding = '{encoding}'")
        fields = ", ".join(f"c{i}" for i in range(len(values)))
        db.execute(f"create table t ({fields})")
        slots = "cast(? as text)" if invalid_text else ", ".join("?" for _ in values)
        db.execute(f"insert into t values ({slots})", values)
        db.commit()
        root, = db.execute("select rootpage from sqlite_schema where name='t'").fetchone()
        if invalid_text:
            assert db.execute("select typeof(c0), cast(c0 as blob) from t").fetchone() == (
                "text", values[0])
        else:
            assert db.execute("select * from t").fetchone() == values
        db.close()
        page = path.read_bytes()[(root - 1) * 4096:root * 4096]
    assert root > 1 and page[0] == 13 and page[3:5] == b"\x00\x01"
    size, i = varint(page, int.from_bytes(page[8:10], "big"))
    rowid, i = varint(page, i)
    assert rowid == 1 and size < 4096 - 35 and i + size <= len(page)
    return page[i:i + size]


def fixtures():
    yield "mixed", payload("UTF-8", (None, 0, 1, -129, -32769, 2**40, -(2**63),
                                     1.25, "a\x00é", b"\x00\xff", "", b""))
    yield "little", payload("UTF-16le", ("𝄞",))
    yield "big", payload("UTF-16be", ("𝄞",))
    yield "invalid", payload("UTF-8", (b"\xff",), invalid_text=True)


def main():
    root = Path(__file__).resolve().parents[3]
    source = (root / "Silmaril/Formats/Sqlite/Record/Row/Checks.lean").read_text()
    print("SQLite", sqlite3.sqlite_version)
    for name, data in fixtures():
        literal = re.search(rf"def {name} : ByteArray :=\s*⟨#\[([^\]]*)\]⟩", source)
        assert literal, name
        assert data == bytes(int(x) for x in literal.group(1).split(",")), name
        print(name, len(data), data.hex())
    assert payload("UTF-8", (None,) * 127) == bytes([129, 1]) + bytes(127)
    assert payload("UTF-8", (bytes(58),)) == bytes([3, 129, 0]) + bytes(58)
    print("Header-size and serial-code varint boundaries passed")


if __name__ == "__main__":
    main()
