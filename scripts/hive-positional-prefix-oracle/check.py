"""Compare the trailing-omission directory scan with pinned PyArrow."""

from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import platform
import subprocess
import tempfile

import pyarrow as pa
import pyarrow.dataset as ds
import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURE = ROOT / "data/parquet-int32-byte-array-file/empty-middle-v2.parquet"
DIGEST = "4417fe68ce84210af4979a2f7ef19d05764fc3ce3bf71f83b25b546658e76f48"
BROKEN_DIGEST = "72a904c768dfb34aa87ef43f18029252ac0a7d040a6231cfcd76cfa79fc0bd32"
COMPLETE = "z=/0007/A.parquet"
PARTIAL = "caf%C3%A9%2f%252F/B%2Eparquet"
MARKER = "__HIVE_DEFAULT_PARTITION__/marker.parquet"
LATE = "fault/late.parquet"
ENDPOINT = "west/-2147483648/D.parquet"
ALTERNATE = "east/7/C.parquet"
EXCLUDED_LATE = "fault/-1/late.parquet"
LISTING = [COMPLETE, PARTIAL, "root.parquet", MARKER, ENDPOINT, PARTIAL]
PREPARED_LISTING = [COMPLETE, PARTIAL, ENDPOINT, ALTERNATE, "root.parquet", COMPLETE]
PARTITIONS = pa.schema([("region", pa.string()), ("rank", pa.int32())])


def assigned(partitioner, path):
    return ds.get_partition_keys(partitioner.parse(path))


def refuses(partitioner, path):
    try:
        assigned(partitioner, path)
    except pa.ArrowInvalid:
        return
    raise AssertionError(f"PyArrow accepted {path!r}")


def controls(uri, literal):
    for profile in (uri, literal):
        assert assigned(profile, "west/file.parquet") == {"region": "west"}
        assert assigned(profile, "file.parquet") == {}
        assert assigned(profile, "west/007/file.parquet") == {"region": "west", "rank": 7}
        assert assigned(profile, "west/-0/file.parquet") == {"region": "west", "rank": 0}
        assert assigned(profile, "west/7/extra/file.parquet") == {"region": "west", "rank": 7}
        assert assigned(profile, MARKER) == {"region": "__HIVE_DEFAULT_PARTITION__"}
        assert assigned(profile, "%GG/file.parquet") == {"region": "%GG"}
        for text in ("+7", "2147483648", " 7 "):
            refuses(profile, f"west/{text}/file.parquet")
    refuses(uri, "%FF/file.parquet")
    assert assigned(literal, "%FF/file.parquet") == {"region": "%FF"}
    assert assigned(uri, PARTIAL) == {"region": "café/%2F"}
    assert assigned(literal, PARTIAL) == {"region": "caf%C3%A9%2f%252F"}


def cell(value):
    if value is None:
        return "null"
    if isinstance(value, bytes):
        return str(list(value))
    return str(value)


def observation(label, root, paths, partitioner, *, failure=None, open_failure=None, rank=None, terminal=False):
    groups = []
    rows = []
    outcome = ("eos",)
    for index, path in enumerate(paths):
        constants = assigned(partitioner, path)
        region = constants.get("region")
        encoded = None if region is None else region.encode("utf-8")
        try:
            parquet = pq.ParquetFile(root / path)
        except (FileNotFoundError, pa.ArrowInvalid) as error:
            reason = "missing" if isinstance(error, FileNotFoundError) else "parquet"
            assert (path, index, reason) == open_failure
            outcome = ("open-error", path, reason)
            break
        for group in range(parquet.num_row_groups):
            try:
                physical = parquet.read_row_group(group, columns=["ordinal", "payload"], use_threads=False)
            except OSError as error:
                assert (path, index, group) == failure
                assert "RLE" in str(error)
                outcome = ("read-error", path, str(group))
                break
            if rank is None or constants.get("rank") == rank:
                groups.append(physical.num_rows)
                rows.extend((encoded, row["ordinal"], constants.get("rank"), encoded, row["payload"])
                            for row in physical.to_pylist())
        else:
            continue
        break
    else:
        assert failure is None and open_failure is None
    return [
        "\t".join((label, "schema", "region", "ordinal", "rank", "region", "payload")),
        "\t".join((label, "batches", *map(str, groups))),
        *("\t".join((label, "row", *map(cell, row))) for row in rows),
        *(["\t".join((label, "terminal", *outcome))] if terminal else []),
    ]


def main(comparator):
    assert platform.python_version() == "3.13.5"
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    wire = FIXTURE.read_bytes()
    assert sha256(wire).hexdigest() == DIGEST and wire[122] == 0
    broken = wire[:122] + b"\x06" + wire[123:]
    assert sha256(broken).hexdigest() == BROKEN_DIGEST
    uri = ds.DirectoryPartitioning(PARTITIONS, segment_encoding="uri")
    literal = ds.DirectoryPartitioning(PARTITIONS, segment_encoding="none")
    controls(uri, literal)

    with tempfile.TemporaryDirectory(prefix="positional-prefix-") as directory:
        root = Path(directory)
        for path in set(LISTING + PREPARED_LISTING + [LATE, EXCLUDED_LATE]):
            file = root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(broken if path in (LATE, EXCLUDED_LATE) else wire)
        expected = observation("uri", root, LISTING, uri)
        expected += observation("literal", root, LISTING, literal)
        expected += observation("late", root, [PARTIAL, COMPLETE, LATE, "unavailable.parquet"],
                                uri, failure=(LATE, 2, 2))
        for label in ("prepared", "prepared-cap"):
            expected += observation(label, root, PREPARED_LISTING, uri, rank=7, terminal=True)
        expected += observation("prepared-late", root,
                                [*PREPARED_LISTING, EXCLUDED_LATE, "missing/0/absent.parquet", ALTERNATE],
                                uri, rank=7, terminal=True, failure=(EXCLUDED_LATE, len(PREPARED_LISTING), 2))
        for profile in (uri, literal):
            dataset = ds.dataset([str(root / path) for path in LISTING], format="parquet",
                                 partitioning=profile, partition_base_dir=str(root))
            fragments = list(dataset.get_fragments())
            assert [Path(fragment.path).relative_to(root).as_posix() for fragment in fragments] == LISTING
            assignments = [assigned(profile, path) for path in LISTING]
            assert [ds.get_partition_keys(fragment.partition_expression) for fragment in fragments] == assignments
            virtual = dataset.to_table(columns=["region", "rank"], use_threads=False).to_pylist()
            assert virtual == [{key: values.get(key) for key in ("region", "rank")}
                               for values in assignments for _ in range(5)]
        command = [str(comparator.resolve())] if comparator else [
            os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
            "-DwarningAsError=true", "--run", str(HERE / "Compare.lean")]
        compared = subprocess.run([*command, str(FIXTURE)], cwd=ROOT, text=True, stdout=subprocess.PIPE)
        if compared.returncode:
            raise RuntimeError(compared.stdout)
        actual = compared.stdout.splitlines()
        assert actual == expected
        rows = sum(line.split("\t")[1] == "row" for line in actual)
        assert rows == 118
    print(f"PyArrow {pa.__version__} matched {rows} projected rows, group counts and the late error controls.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--comparator", type=Path, help="run a compiled Lean comparator")
    main(parser.parse_args().comparator)
