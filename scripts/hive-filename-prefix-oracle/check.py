"""Compare optional trailing filename assignments with pinned PyArrow."""

from argparse import ArgumentParser
from difflib import unified_diff
from hashlib import sha256
import os
from pathlib import Path
import platform
import runpy
import subprocess
import tempfile

import pyarrow as pa
import pyarrow.dataset as ds

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAIR = runpy.run_path(str(HERE.parent / "hive-positional-prefix-oracle/check.py"))
FIXTURE = PAIR["FIXTURE"]
COMPLETE = "rank=19/z=_0007_A%2Eparquet"
OMITTED_RANK = "ignored_99/caf%C3%A9%5f%2f%252F_tail%GG.parquet"
MARKER = "%5F%5FHIVE%5FDEFAULT%5FPARTITION%5F%5F_marker.parquet"
LATE = PAIR["LATE"]
LISTING = [COMPLETE, OMITTED_RANK, "region=ignored/root.parquet", MARKER, "west_-2147483648_D.parquet", OMITTED_RANK]

assigned = PAIR["assigned"]
refuses = PAIR["refuses"]
observation = PAIR["observation"]


def controls(uri, literal):
    assert assigned(uri, OMITTED_RANK) == {"region": "café_/%2F"}
    assert assigned(literal, OMITTED_RANK) == {"region": "caf%C3%A9%5f%2f%252F"}
    assert assigned(uri, MARKER) == {"region": "__HIVE_DEFAULT_PARTITION__"}
    assert assigned(literal, MARKER) == {"region": MARKER.split("_")[0]}
    refuses(uri, "%FF_file.parquet")
    assert assigned(literal, "%FF_file.parquet") == {"region": "%FF"}
    for profile in (uri, literal):
        assert assigned(profile, COMPLETE) == {"region": "z=", "rank": 7}
        assert assigned(profile, "dir_9/west_file.parquet") == {"region": "west"}
        assert assigned(profile, "rank=77/file.parquet") == {}
        assert assigned(profile, "west_7_extra_x.parquet") == {"region": "west", "rank": 7}
        assert assigned(profile, "west_7_") == {"region": "west", "rank": 7}
        assert assigned(profile, "%GG_file.parquet") == {"region": "%GG"}
        for path in ("west__x.parquet", "west_+7_x.parquet", "west_2147483648_x.parquet"):
            refuses(profile, path)


def main(comparator):
    assert platform.python_version() == "3.13.5"
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    wire = FIXTURE.read_bytes()
    assert sha256(wire).hexdigest() == PAIR["DIGEST"] and wire[122] == 0
    uri = ds.FilenamePartitioning(PAIR["PARTITIONS"], segment_encoding="uri")
    literal = ds.FilenamePartitioning(PAIR["PARTITIONS"], segment_encoding="none")
    controls(uri, literal)
    with tempfile.TemporaryDirectory(prefix="filename-prefix-") as directory:
        root = Path(directory)
        for path in set(LISTING + [LATE]):
            file = root / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(wire if path != LATE else wire[:122] + b"\x06" + wire[123:])
        expected = observation("uri", root, LISTING, uri)
        expected += observation("literal", root, LISTING, literal)
        expected += observation("late", root, [OMITTED_RANK, COMPLETE, LATE, "unavailable.parquet"],
                                uri, failure=(LATE, 2, 2))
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
        assert actual == expected, "\n".join(unified_diff(expected, actual, "PyArrow", "Lean", lineterm=""))
        rows = sum(line.split("\t")[1] == "row" for line in actual)
        assert rows == 73
    print(f"PyArrow {pa.__version__} FilenamePartitioning matched {rows} projected rows, group counts and the late failure.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--comparator", type=Path, help="run a compiled Lean comparator")
    main(parser.parse_args().comparator)
