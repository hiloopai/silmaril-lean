"""Single-table session LIMITs against the pinned SQLite CLI on Linux x86-64."""
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import oracle, successful
from check_file import session, stamp
from check_memory import session as memory_session


SETUP = """
CREATE TABLE t(id INTEGER PRIMARY KEY, "offset" TEXT) STRICT;
INSERT INTO t VALUES (9,'nine'),(-4,'low'),(3,NULL),(1,'λ');
CREATE TABLE bag(v INTEGER) STRICT;
INSERT INTO bag VALUES (8),(8),(5);
"""
SETUP_KINDS = "ok changed ok changed"
SELECT = "SELECT * FROM t "
READS = [(SELECT + tail, ["id", "offset"]) for tail in (
    "LIMIT 2", "LIMIT 0", "LIMIT -2", "LIMIT -2 OFFSET 1",
    "ORDER BY id DESC LIMIT 2 OFFSET 1", "ORDER BY id DESC LIMIT 1,2",
    "ORDER BY rowid ASC LIMIT 2 OFFSET -1", "LIMIT -1,2", "LIMIT 2,-1",
    "LIMIT 9 OFFSET 4", "LIMIT 2 OFFSET 9", "LIMIT 1,0",
    "WHERE id = 3 ORDER BY rowid DESC LIMIT 1", "WHERE rowid = 3 LIMIT 1 OFFSET 1",
    "WHERE id = 7 LIMIT -1", "LiMiT /* count */ +002 OfFsEt -0",
    "LIMIT -9223372036854775808 OFFSET 1", "LIMIT 9223372036854775807 OFFSET 1",
    "LIMIT 1 OFFSET -9223372036854775808", "LIMIT 9223372036854775807,1",
    "LIMIT " + "0" * 399 + "2",
)] + [
    ('SELECT "offset", rowid FROM t ORDER BY id DESC LIMIT 1,2', ["offset", "id"]),
    ("SELECT v FROM bag LIMIT 2", ["v"]),
    ("SELECT rowid,v FROM bag ORDER BY rowid DESC LIMIT 1 OFFSET 1", ["rowid", "v"]),
]

# SQLite accepts these, including the out-of-range negative number rounded as a REAL.
OUTSIDE = [SELECT + tail for tail in (
    "LIMIT 1.0", "LIMIT '2'", "LIMIT 0x2", "LIMIT 1_0", "LIMIT 1+1",
    "LIMIT (2)", "LIMIT - 2", "LIMIT 1 OFFSET 1e0", "LIMIT 0 OFFSET NULL",
    "LIMIT -9223372036854775809", "LIMIT " + "0" * 400 + "2",
    'ORDER BY "offset" LIMIT 0',
)]
INVALID = [SELECT + tail for tail in (
    "OFFSET 1", "LIMIT", "LIMIT 1 OFFSET", "LIMIT 1,", "LIMIT 1,2 OFFSET 3",
    "LIMIT 1 OFFSET 2,3", "LIMIT 1 LIMIT 2", "LIMIT 1 ORDER BY id",
    "LIMIT 1offset 2", "LIMIT NULL", "LIMIT ?1", "LIMIT 1 OFFSET 0.5",
    "LIMIT 9223372036854775808", "LIMIT 1 OFFSET 9223372036854775808",
    "ORDER BY missing LIMIT 0", "WHERE missing=1 LIMIT 0",
)] + ["SELECT missing FROM t LIMIT 0", "SELECT * FROM missing LIMIT 0"]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        sql = oracle(directory)
        path = directory / "packed.db"
        session(path, SETUP, SETUP_KINDS)
        before, files = stamp(path), set(directory.iterdir())

        queries = [query for query, _ in READS]
        script = ";\n".join(queries)
        kinds = " ".join(["rows"] * len(queries))
        packed = session(path, script, kinds)
        memory = memory_session(directory, SETUP + script, SETUP_KINDS + " " + kinds)
        for (query, columns), actual, line in zip(READS, packed, memory[-len(queries):], strict=True):
            raw = successful(sql("-json", ":memory:", SETUP + query))
            # The CLI emits nothing for zero rows. Still check the native column labels.
            records = json.loads(raw or "[]")
            assert all(list(row) == columns for row in records), (query, records)
            expected = {"columns": columns, "rows": [list(row.values()) for row in records]}
            assert actual == line["detail"] == expected, (query, actual, line, expected)
        assert stamp(path) == before and set(directory.iterdir()) == files

        for query in OUTSIDE:
            successful(sql("-readonly", path, query))
        for query in INVALID:
            result = sql("-readonly", path, query)
            assert result.returncode != 0 and result.stderr and not result.stdout, result
        refused = OUTSIDE + INVALID
        details = session(path, ";\n".join(refused + [queries[0]]), "error " * len(refused) + "rows")
        assert all(details[:-1]) and details[-1] == packed[0]
        assert stamp(path) == before and set(directory.iterdir()) == files
        session(directory / "absent.db", SELECT + "LIMIT 0", "error")
        assert set(directory.iterdir()) == files
        print(f"SQLite 3.54.1 LIMIT checks passed for {len(READS)} reads in both sessions, "
              f"{len(OUTSIDE)} profile exclusions and {len(INVALID)} shared errors.")


if __name__ == "__main__":
    main()
