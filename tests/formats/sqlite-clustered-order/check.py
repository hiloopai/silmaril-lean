"""Reuse the pinned correspondence files, then vary secondary order independently."""
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


def check(shell, folder):
    driver = Path(__file__).resolve().parents[1] / "sqlite-clustered-correspondence/check.py"
    runpy.run_path(str(driver))["check"](shell, folder)
    va = (folder / "va").read_bytes()

    # Reverse the two (22,5) entries. Only the appended b distinguishes them.
    pos = 1024 + 8 + 2 * 2
    (folder / "suffix").write_bytes(va[:pos] + va[pos+2:pos+4] + va[pos:pos+2] + va[pos+4:])

    # Swap only the two live interior payloads. Leave the child links unchanged.
    many = (folder / "interior").read_bytes()
    assert many[1036:1040] == bytes.fromhex("01f401e8")
    assert many[1528] == many[1516] == 7
    (folder / "interior-swap").write_bytes(
        many[:1517] + many[1529:1536] + many[1524:1529] + many[1517:1524] + many[1536:])

    owner = bytes.fromhex("04010101040516")  # (4,5,22)
    index = bytes.fromhex("04010101160504")  # (22,5,4)
    assert va.count(owner) == va.count(index) == 1 and 512 < va.index(owner) < 1024 < va.index(index)
    # Duplicate PK (-3,5) on both trees, with either distinct or identical v.
    for name, v in [("shared-pk", 23), ("equal", 22)]:
        data = va.replace(owner, owner[:4] + bytes([253, 5, v]))
        (folder / name).write_bytes(data.replace(index, index[:4] + bytes([v, 5, 253])))
    # One-byte BLOB instead of integer v. Still decodable at full width.
    (folder / "blob").write_bytes(va.replace(index, bytes.fromhex("040e0101160504")))
    (folder / "absent-page").write_bytes(va[:1024])

    subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                    "--run", Path(__file__).with_name("Check.lean"), folder], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
