"""Optional comparison with a temporary instrumented build. Stock SQL remains the oracle."""
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

TEST = runpy.run_path(str(Path(__file__).with_name("check.py")))
SRC = TEST["BASE"]["ROOT"] / "corpus/sqlite/upstream/sqlite-amalgamation-3540100"
PINS = {
    "sqlite3.c": "0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52",
    "shell.c": "00c5cba13701f8c02771f147190aca4faacdf6f6b0def48246fc6c2af656e9ee",
    "sqlite3.h": "d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c",
}


def build(tmp):
    for name, digest in PINS.items():
        assert TEST["sha"](SRC / name) == digest
    source = (SRC / "sqlite3.c").read_text()

    def after(anchor, code):
        nonlocal source
        assert source.count(anchor) == 1, anchor
        source = source.replace(anchor, anchor + "\n" + code)

    after("int saved_v2 = pCheck->v2;\n  u8 savedIsInit = 0;", r'''
        if(pCheck->v0==2) fprintf(stderr,"enter %u %d\n",iPage,pCheck->mxErr);''')
    after("/* Check for integer primary key out of range */", r'''
        if(pPage->intKey && pCheck->v0==2){
          fprintf(stderr,"cell %u %d %lld %lld %d %d %lld\n",iPage,i,
            (long long)info.nKey,(long long)maxKey,keyCanBeEqual,pCheck->mxErr,(long long)pCheck->nRow);
        }''')
    after("*piMinKey = maxKey;", r'''
        if(pCheck->v0==2) fprintf(stderr,"return %u %lld %d\n",iPage,(long long)maxKey,pCheck->mxErr);''')
    after("sqlite3MemSetArrayInt64(aCnt, i, sCheck.nRow);", r'''
        fprintf(stderr,"root %u %lld %d\n",aRoot[i],(long long)sCheck.nRow,sCheck.mxErr);''')
    after("pnErr->u.i -= nErr-1;", r'''
        fprintf(stderr,"emit %d %lld\n",nErr,(long long)pnErr->u.i);''')
    code, tool = tmp / "sqlite3.c", tmp / "traced"
    code.write_text(source)
    subprocess.run(["cc", "-O0", "-I", SRC, SRC / "shell.c", code, "-lm", "-ldl",
                    "-lpthread", "-o", tool], check=True)
    return tool


def compare(tmp):
    tool = build(tmp)
    cases = cells = 0

    def verify(file, mode, cap, limit, steps, paid, stock):
        nonlocal cases, cells
        suffix = "" if cap == "default" else f"({limit if cap == 'all' else cap})"
        result = subprocess.run([tool, "-init", "/dev/null", "-batch", "-bail", "-readonly",
                                 "-json", file, "PRAGMA main." + mode + suffix],
                                capture_output=True, text=True, check=True, timeout=30)
        assert [x[mode] for x in json.loads(result.stdout)] == stock
        lines = result.stderr.splitlines()
        left, count = limit, 0
        expected = []
        for page, cell, key, upper, leaf_rows in steps:
            count += leaf_rows
            expected.append([page, cell, key, upper, int(leaf_rows > 0), left, count])
            left -= int(key > upper or (key == upper and not leaf_rows))
        actual = [list(map(int, x.split()[1:])) for x in lines if x.startswith("cell ")]
        assert actual == expected, (file.name, mode, cap)
        assert left == limit - paid and f"emit {paid} {left}" in lines
        roots = [x for x in lines if x.startswith("root ")]
        assert roots[0] == f"root 2 {count} {left}"
        if left == 0:
            assert len(roots) == 1 and len(stock) == 1
        if file.name == "branch-separator" and cap == "1":
            assert "return 13 40 0" in lines and count == 4
        if file.name == "branch-separator" and cap == "2":
            assert "return 13 37 1" in lines and "enter 12 0" in lines and count == 4
        if file.name == "branch-hidden" and cap == "2":
            assert "return 13 38 1" in lines and count == 40
        cases += 1
        cells += len(steps)

    TEST["compare"](tmp, verify)
    print(f"{cases} traced SQLite runs passed ({cells} signed comparisons)")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory))
