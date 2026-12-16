import hashlib
from pathlib import Path
import subprocess
import tempfile
import zipfile

DIGESTS = {
    65535: "4a36eae24f0701d14562fd40b26ae46f167f3298ff5d644afd7cd2397c9872fc",
    65536: "c115b4adee9f544a8da6f7c86ff693e0a133d95dd5bfa8bde6eaf548f26c6506",
}


def check(path, count):
    with zipfile.ZipFile(path, "w", allowZip64=count > 65535) as archive:
        for index in range(count):
            archive.writestr(zipfile.ZipInfo(str(index)), b"")
    with zipfile.ZipFile(path) as archive:
        assert len(archive.infolist()) == count and archive.testzip() is None
    raw = path.read_bytes()
    assert raw[-22:-10] == bytes.fromhex("504b050600000000ffffffff")
    digest = hashlib.sha256(raw).hexdigest()
    if digest != DIGESTS[count]:
        raise ValueError(f"{count}-entry fixture SHA-256 mismatch: {digest}")
    print(len(raw), digest, flush=True)
    driver = Path(__file__).with_name("Count.lean")
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--run", driver, path, str(count)], check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for count in (65535, 65536):
            check(Path(tmp) / "count.zip", count)
