#!/usr/bin/env python3
"""Differential and adversarial run of storeld-preflight against upstream storeld-run.

Needs a Linux x86-64 host, an unmodified upstream `storeld-run` and a packed upstream
closure at its store paths, for example from fzakaria/storeld at
70cd3b59a46bb54981a105546c9d83a86f831e6e:

    nix build github:fzakaria/storeld/70cd3b59a46bb54981a105546c9d83a86f831e6e#storeld-run ...
    (also #farm-x86_64, #sshd-x86_64 and #farm-stdenv)

    python3 -I tools/storeld-preflight/tests/upstream.py \\
        --preflight .lake/build/bin/storeld-preflight \\
        --loader /nix/store/...-storeld-run-x86_64/bin/storeld-run \\
        --root /nix/store/...-farm-1.0-x86_64/bin/farm-1.0 [--root ...] \\
        [--install-fixture] [--out DIR]

Each `--root` runs raw `storeld-run --verify --stats ROOT` and `storeld-preflight
--stats --loader LOADER --root-sha256 SHA -- ROOT`, and compares the closure size and root
digest. The first root's executable and its first dependency are then copied to a scratch
directory. Their embedded names and reference paths are rewritten to the shorter scratch paths
(a NUL ends each string early, so no offsets move). The rewritten pair is a valid closure, the
positive control. Each mutation of that pair runs through raw `storeld-run --verify` and through
storeld-preflight with a loader that records whether it started.

`--install-fixture` writes the Phase 3a fixture files at their absolute /nix/store paths
(this needs write access there) and runs them through storeld-preflight and the real loader.

The script never modifies files it did not create. It exits 1 if a preflight expectation fails.
"""

import argparse
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

PT_LOAD = 1
PT_STORELD = 0x6574534C
FIELDS = ["magic", "arch", "flags", "slots_off", "relro_off", "relro_size", "relr_off",
          "relr_size", "entry", "nrefs", "refs_off", "nimports", "imports_off", "nexports",
          "exports_off", "name_off"]


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


class Image:
    """The ELF program headers and STORELD1 header of one file."""

    def __init__(self, data):
        self.data = bytearray(data)
        phoff, = struct.unpack_from("<Q", data, 32)
        phentsize, phnum = struct.unpack_from("<HH", data, 54)
        self.phdrs = []
        for i in range(phnum):
            p_type, p_flags, p_off, p_vaddr, _, p_filesz, p_memsz, _ = struct.unpack_from(
                "<IIQQQQQQ", data, phoff + i * phentsize)
            self.phdrs.append((p_type, p_flags, p_off, p_vaddr, p_filesz, p_memsz))
        meta = [p for p in self.phdrs if p[0] == PT_STORELD]
        assert len(meta) == 1, "expected one PT_STORELD"
        self.hdr = meta[0][2]
        self.limit = meta[0][4]

    def field(self, name):
        if name == "magic":
            return struct.unpack_from("<Q", self.data, self.hdr)[0]
        return struct.unpack_from("<I", self.data, self.hdr + 8 + 4 * (FIELDS.index(name) - 1))[0]

    def set_field(self, name, value):
        struct.pack_into("<I", self.data, self.hdr + 8 + 4 * (FIELDS.index(name) - 1), value)

    def string(self, off):
        start = self.hdr + off
        return bytes(self.data[start:self.data.index(0, start)]).decode()

    def put_string(self, off, text):
        old = self.string(off)
        raw = text.encode()
        assert len(raw) <= len(old), f"{text!r} is longer than {old!r}"
        start = self.hdr + off
        self.data[start:start + len(raw) + 1] = raw + b"\0"

    def ref(self, slot):
        base = self.hdr + self.field("refs_off") + 36 * slot
        digest = bytes(self.data[base:base + 32])
        path_off, = struct.unpack_from("<I", self.data, base + 32)
        return digest, path_off

    def set_ref_hash(self, slot, digest):
        base = self.hdr + self.field("refs_off") + 36 * slot
        self.data[base:base + 32] = digest

    def import_slot_offset(self, index):
        return self.hdr + self.field("imports_off") + 12 * index

    def profile(self):
        h = {name: self.field(name) for name in FIELDS}
        return {
            "phdrs": [{"type": hex(t), "flags": f, "off": hex(o), "vaddr": hex(v),
                       "filesz": hex(fs), "memsz": hex(ms)} for t, f, o, v, fs, ms in self.phdrs],
            "header": {k: (hex(v) if k == "magic" else v) for k, v in h.items()},
            "name": self.string(h["name_off"]),
            "refs": [self.string(self.ref(s)[1]) for s in range(h["nrefs"])],
        }


def run(cmd, cwd=None, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=120)
    status = proc.returncode if proc.returncode >= 0 else 128 - proc.returncode
    return {"cmd": cmd, "status": status, "stdout": proc.stdout, "stderr": proc.stderr}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--preflight", required=True)
    ap.add_argument("--loader", required=True)
    ap.add_argument("--root", action="append", required=True)
    ap.add_argument("--install-fixture", action="store_true")
    ap.add_argument("--out")
    args = ap.parse_args()
    pre = str(Path(args.preflight).resolve())
    loader = args.loader
    results = {"loader": loader, "loader_sha256": sha256(loader), "positive": [],
               "adversarial": [], "profiles": {}}
    failures = []

    def check(name, ok, detail=""):
        print(("ok   " if ok else "FAIL ") + name + (f"  ({detail})" if detail else ""))
        if not ok:
            failures.append(name)

    # 1. The packed upstream closures, unmodified.
    for root in args.root:
        digest = sha256(root)
        raw = run([loader, "--verify", "--stats", root])
        only = run([pre, "--check-only", "--stats", "--root-sha256", digest, "--", root])
        wrapped = run([pre, "--stats", "--loader", loader, "--root-sha256", digest, "--", root])
        for line in only["stdout"].splitlines()[1:]:
            path = line.split()[-1]
            results["profiles"][path] = Image(Path(path).read_bytes()).profile()
        count = len(only["stdout"].splitlines()) - 1
        same = (raw["status"] == wrapped["status"] and raw["stdout"] == wrapped["stdout"]
                and f"loaded {count} store paths" in raw["stderr"]
                and f"root sha256:{digest}" in raw["stderr"])
        results["positive"].append({"root": root, "sha256": digest, "raw": raw,
                                    "check_only": only, "preflight": wrapped})
        check(f"accepts {root}", only["status"] == 0, f"{count} store paths")
        check(f"same run as raw storeld-run for {root}", same,
              f"raw {raw['status']}, wrapped {wrapped['status']}")

    # 2. Mutations of a scratch copy of the first root and its first dependency.
    scratch = Path(tempfile.mkdtemp(prefix="sl.", dir="/tmp"))
    try:
        root_img = Image(Path(args.root[0]).read_bytes())
        _, dep_off = root_img.ref(0)
        dep_img = Image(Path(root_img.string(dep_off)).read_bytes())
        r_path, d_path = str(scratch / "r"), str(scratch / "d")
        root_img.put_string(root_img.field("name_off"), r_path)
        root_img.put_string(dep_off, d_path)
        dep_img.put_string(dep_img.field("name_off"), d_path)

        marker = scratch / "loader-ran"
        tracer = scratch / "tracing-loader"
        tracer.write_text(f'#!/bin/sh\ntouch "{marker}"\nexec "{loader}" "$@"\n')
        tracer.chmod(0o755)

        def case(name, root_bytes, dep_bytes, expect, note, root_name=r_path, pin=None, cwd=None):
            for p in scratch.glob("[rd]*"):
                p.unlink()
            if root_bytes is not None:
                (Path(cwd or "/") / root_name).write_bytes(root_bytes)
            if dep_bytes is not None:
                Path(d_path).write_bytes(dep_bytes)
            if marker.exists():
                marker.unlink()
            raw = run([loader, "--verify", "--", root_name], cwd=cwd)
            flags = ["--root-sha256", pin] if pin else []
            wrapped = run([pre, "--loader", str(tracer), *flags, "--", root_name], cwd=cwd)
            started = marker.exists()
            results["adversarial"].append({"case": name, "note": note, "raw": raw,
                                           "preflight": wrapped, "loader_started": started})
            if expect == "run":
                ok = wrapped["status"] == raw["status"] == 0 and started
            else:
                ok = wrapped["status"] == expect and not started
            check(f"{name}: raw {raw['status']}, preflight {wrapped['status']}"
                  f"{' (loader started)' if started else ''}", ok, note)

        def with_dep_hash(img, dep):
            img = Image(bytes(img.data))
            img.set_ref_hash(0, hashlib.sha256(dep).digest())
            return img

        dep_ok = bytes(dep_img.data)
        good = with_dep_hash(root_img, dep_ok)
        case("positive control", bytes(good.data), dep_ok, "run", "rewritten closure loads")

        flipped = bytearray(dep_ok)
        flipped[-1] ^= 1
        case("tampered dependency byte", bytes(good.data), bytes(flipped), 126,
             "last file byte of the dependency")
        case("missing dependency", bytes(good.data), None, 127, "dependency file removed")

        cyc = Image(bytes(dep_img.data))
        cyc.put_string(cyc.ref(0)[1], r_path)
        cyc_root = with_dep_hash(root_img, bytes(cyc.data))
        case("cycle (root <-> dependency)", bytes(cyc_root.data), bytes(cyc.data), 126,
             "a hash-consistent cycle needs a SHA-256 fixed point")
        cyc_run = run([loader, "--", r_path])
        results["adversarial"].append({"case": "cycle without --verify (raw only)",
                                       "raw": cyc_run, "note": "upstream skips digests"})
        print(f"info cycle without --verify: raw storeld-run exits {cyc_run['status']}")

        def header_case(name, edit, note):
            img = Image(bytes(good.data))
            edit(img)
            case(name, bytes(img.data), dep_ok, 126, note)

        header_case("entry outside the image", lambda i: i.set_field("entry", 0x7FFF0000),
                    "validate_header does not bound entry")
        header_case("relr_off outside the image",
                    lambda i: (i.set_field("relr_off", 0x7FFF0000), i.set_field("relr_size", 8)),
                    "validate_header does not bound relr_off")

        def relr_into_text(i):
            # An even RELR word 0 (stored in the unused tail of the shortened name) makes
            # apply_relr add the base to the first word of the read-only ELF header page.
            off = i.field("name_off") + len(r_path) + 1
            off += -off % 8
            struct.pack_into("<Q", i.data, i.hdr + off, 0)
            i.set_field("relr_off", off)
            i.set_field("relr_size", 8)
        header_case("RELR target in the R-X load", relr_into_text,
                    "upstream does not bound RELR targets")

        def bad_import_slot(i):
            struct.pack_into("<H", i.data, i.import_slot_offset(0), 0xFFFF)
        img = Image(bytes(good.data))
        bad_import_slot(img)
        case("import slot >= nrefs", bytes(img.data), dep_ok, 126,
             "imports are unused at load time upstream")

        case("wrong --root-sha256", bytes(good.data), dep_ok, 126,
             "upstream has no root digest", pin="00" * 32)

        flag_root = Image(bytes(good.data))
        flag_root.put_string(flag_root.field("name_off"), "--stats")
        case("root path '--stats' after --", bytes(flag_root.data), dep_ok, "run",
             "relative root named like a flag", root_name="--stats", cwd=str(scratch))
        no_sep = run([loader, "--verify", "--stats"], cwd=str(scratch))
        results["adversarial"].append({"case": "raw storeld-run --verify --stats (no --)",
                                       "raw": no_sep, "note": "the flag is consumed"})
        print(f"info raw storeld-run without --: exits {no_sep['status']}")
    finally:
        shutil.rmtree(scratch)

    # 3. The proved Phase 3a fixture at its absolute paths, through the real loader.
    if args.install_fixture:
        dump = Path(tempfile.mkdtemp(prefix="storeld-fixture."))
        try:
            subprocess.run([pre, "--dump-fixtures", str(dump)], check=True, capture_output=True)
            manifest = dict(line.split()[:2] for line in (dump / "manifest").read_text().splitlines()
                            if line.startswith("root"))
            installed = []
            for f in (dump / "ok").rglob("*"):
                if f.is_file():
                    target = Path("/") / f.relative_to(dump / "ok")
                    if target.exists():
                        sys.exit(f"refusing to overwrite {target}")
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(f, target)
                    installed.append(target)
            try:
                root = manifest["root"]
                pin = manifest["root-sha256"]
                raw = run([loader, "--verify", "--stats", root])
                wrapped = run([pre, "--stats", "--loader", loader, "--root-sha256", pin, "--", root])
                results["fixture"] = {"root": root, "sha256": pin, "raw": raw, "preflight": wrapped}
                check(f"Phase 3a fixture through the real loader: raw {raw['status']}, "
                      f"preflight {wrapped['status']}", raw["status"] == wrapped["status"] == 7)
            finally:
                for target in installed:
                    target.unlink()
                for target in installed:
                    for parent in target.parents:
                        if parent in (Path("/nix/store"), Path("/nix"), Path("/")):
                            break
                        if parent.exists() and not any(parent.iterdir()):
                            parent.rmdir()
        finally:
            shutil.rmtree(dump)

    if args.out:
        out = Path(args.out)
        out.mkdir(parents=True, exist_ok=True)
        (out / "upstream-differential.json").write_text(json.dumps(results, indent=2) + "\n")
        print(f"wrote {out / 'upstream-differential.json'}")
    if failures:
        print(f"{len(failures)} failed: " + "; ".join(failures))
        return 1
    print("upstream.py: all preflight expectations held")
    return 0


if __name__ == "__main__":
    sys.exit(main())
