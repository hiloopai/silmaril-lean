import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import zipfile
import zlib
from unittest.mock import patch


class Stream(io.BytesIO):
    def seek(self, *args):
        raise io.UnsupportedOperation()


def make_zip(stream, wide):
    buf = Stream() if stream else io.BytesIO()
    with zipfile.ZipFile(buf, "w") as archive:
        info = zipfile.ZipInfo("a")
        info.extra = bytes.fromhex("feca02003412")
        info.comment = b"entry"
        with archive.open(info, "w", force_zip64=wide) as entry:
            entry.write(b"abc")
        if not stream:
            archive.writestr(zipfile.ZipInfo("b"), b"")
        archive.comment = b"archive"
    raw = buf.getvalue()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        assert archive.read("a") == b"abc" and archive.testzip() is None
    return raw


def make_gzip():
    buf = io.BytesIO()
    with gzip.GzipFile(filename="a", mode="wb", fileobj=buf,
                       compresslevel=9, mtime=0x12345678) as member:
        member.write(b"abc")
    named = buf.getvalue()
    head = (named[:3] + b"\x1f" + named[4:10] + b"\x06\x00xy\x02\x00pq"
            + named[10:12] + b"hi\0")
    crc = (zlib.crc32(head) & 65535).to_bytes(2, "little")
    full = head + crc + named[12:]
    assert zlib.decompress(full, 31) == gzip.decompress(named) == b"abc"
    return named, full


def make_libarchive():
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "input.tar"
        output = Path(tmp) / "output.zip"
        with tarfile.open(source, "w") as archive:
            info = tarfile.TarInfo("archive.txt")
            info.size = 4
            archive.addfile(info, io.BytesIO(b"abcd"))
        subprocess.run(["bsdtar", "--format", "zip", "-cf", output, "--options",
                        "zip:zip64", f"@{source}"], env={**os.environ, "TZ": "UTC"}, check=True)
        with zipfile.ZipFile(output) as archive:
            assert archive.read("archive.txt") == b"abcd"
        return output.read_bytes()


def embedded(topic, name):
    root = Path(__file__).resolve().parents[2] / "Silmaril/Formats"
    source = (root / topic / "Examples.lean").read_text(encoding="utf-8")
    match = re.search(rf"private def {name} : ByteArray := ⟨#\[([\d,\s]+)\]⟩", source)
    assert match, name
    return bytes(int(x) for x in match[1].split(","))


def check(topic, name, actual):
    if embedded(topic, name) != actual:
        raise ValueError(f"{name} differs from the embedded fixture")
    print(name, len(actual), hashlib.sha256(actual).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bsdtar", action="store_true", help="also reproduce the libarchive fixture")
    options = parser.parse_args()
    check("Zip", "classic", make_zip(False, False))
    check("Zip", "stream32", make_zip(True, False))
    with patch.object(zipfile, "ZIP64_LIMIT", 2):
        check("Zip", "stream64", make_zip(True, True))
    lib = embedded("Zip", "libarchive64")
    if hashlib.sha256(lib).hexdigest() != "795e38102f8e9f1ddba4d485d68165cf72ec48b2690dbd86fae5a0f088fbc697":
        raise ValueError("libarchive64 SHA-256 mismatch")
    with zipfile.ZipFile(io.BytesIO(lib)) as archive:
        assert archive.read("archive.txt") == b"abcd"
    if options.bsdtar:
        check("Zip", "libarchive64", make_libarchive())
    else:
        print("libarchive64 verified embedded bytes without running bsdtar")
    named, full = make_gzip()
    check("Compression/Gzip/Wire", "named", named)
    check("Compression/Gzip/Wire", "allFlags", full)
