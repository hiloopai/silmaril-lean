"""Regress complete-record comparison on disposable SQLite 3.54.1 files."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

SOURCE_ID = "2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
TABLE = 'CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID'
ROWS = "VALUES(5,22,-3),(-2,11,7),(1,NULL,-3),(5,22,4)"


def check(shell, folder):
    def create(name, rows=ROWS, key='"v", "a"'):
        path = folder / name
        sql = (f'pragma page_size=512; pragma auto_vacuum=none; {TABLE}; '
               f'CREATE INDEX "i" ON "t"({key}); INSERT INTO t {rows}; '
               'SELECT sqlite_source_id();')
        out = subprocess.check_output([shell, "-batch", "-init", "/dev/null", "-bail", path, sql],
                                      text=True)
        assert out.strip() == SOURCE_ID
        return path.read_bytes()

    va = create("va")
    ab = create("ab", key='"a", "b"')
    many = create("interior", "WITH RECURSIVE ns(i) AS (VALUES(1) UNION ALL "
                  "SELECT i+1 FROM ns WHERE i<120) SELECT i, CASE WHEN i>60 THEN 1 END, 1000-i FROM ns")
    assert [hashlib.sha256(image).hexdigest() for image in [ab, va, many]] == [
        "fa6ca7dac5fa6f6182601e79799a317519aa4274a8858630aebab3f8e8078d1d",
        "410681ec805ef3b3c598c25ff54c6850e308cbf3eb1104feb0baacb1b2ad1f6d",
        "11fb9e61c08e673f973902c4a7680dcd3c291ccbfc12cc43f4502cc74c2a3a48",
    ]
    assert many[512] == many[1024] == 0x02
    assert len(va) == 1536 and va[512] == va[1024] == 0x0a

    # Change NULL to zero in a secondary interior record (NULL,39,961).
    # Use the first live cell pointer. Unused bytes also contain copies.
    assert many[1036:1038] == bytes.fromhex("01f4")
    assert many[1528:1536] == bytes.fromhex("07040001022703c1")
    (folder / "interior-stale").write_bytes(many[:1530] + b"\x08" + many[1531:])
    # Set a primary key component to NULL, without changing the payload length.
    primary = bytes.fromhex("04010900fd")
    assert va.count(primary) == 1 and 512 < va.index(primary) < 1024
    (folder / "primary").write_bytes(va.replace(primary, bytes.fromhex("04010000fd")))

    # Preserve the original catalog and primary tree. Transplant just the index leaf.
    for name, rows in [("missing", ROWS.removesuffix(",(5,22,4)")), ("extra", ROWS + ",(5,22,6)")]:
        donor = create(name, rows)
        assert len(donor) == len(va) and donor[1024] == 0x0a
        (folder / name).write_bytes(va[:1024] + donor[1024:])

    # Equal-size edits of the last secondary record: (22,5,4).
    old = bytes.fromhex("04010101160504")
    assert va.count(old) == 1 and va.index(old) >= 1024
    for name, data in [("stale", "04010101170504"), ("duplicate", "040101011605fd"),
                       ("width", "03020200160504"), ("decode", "040a0101160504")]:
        (folder / name).write_bytes(va.replace(old, bytes.fromhex(data)))

    # Swap two pointers without changing the multiset.
    i = 1024 + 8
    (folder / "reverse").write_bytes(va[:i] + va[i+2:i+4] + va[i:i+2] + va[i+4:])

    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
