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
        [--root /nix/store/...-farm-1.0-x86_64/bin/farm-1.0 ...] [--install-fixture] [--out DIR]

    python3 -I tools/storeld-preflight/tests/upstream.py \\
        --preflight .lake/build/bin/storeld-preflight --admission-selftest

Each `--root` runs raw `storeld-run --verify --stats ROOT` and `storeld-preflight
--stats --loader LOADER --root-sha256 SHA -- ROOT`, and compares the closure size and root
digest. The first root's executable and its first dependency are then copied to a scratch
directory. Their embedded names and reference paths are rewritten to the shorter scratch paths
(a NUL ends each string early, so no offsets move). The rewritten pair is a valid closure, the
positive control. Each mutation of that pair runs through raw `storeld-run --verify` and through
storeld-preflight with a loader that records whether it started.

`--install-fixture` writes the Phase 3a fixture files at their absolute /nix/store paths
(this needs write access there), adds the fixture root to the roots of the positive and
admission runs, and runs it through storeld-preflight and the real loader, also with the
proved Phase 4c admission files of `--dump-fixtures` at `--now 1500` and `--now 2000`. The
scratch mutations need a `--root`.

Phase 4c admission: for each root the script builds signatureless Kairos and Chronos logs
with SHA-256 Merkle Tree Certificates (`scripts/mtc/reference.py`), encodes trust stores and
certs in the `Admission.Codec` formats, and runs storeld-preflight with them in front of the
real loader: an admitted run must equal the raw `storeld-run --verify --stats` run (also after
Kairos coalescing), and a retired epoch, an expired, not yet valid, revoked or pruned Chronos
entry, a stale landmark, a mutated proof and a cross-plane cert swap must exit 126 without
starting the loader.

`--admission-selftest` needs no loader and no root: it regenerates the nine admission files of
`storeld-preflight --dump-fixtures` in Python from the labels of `Admission.ExampleDefs` and the
dumped fixture images, and requires them to be byte-identical.

The script never modifies files it did not create. It exits 1 if a preflight expectation fails.
"""

import argparse
import contextlib
import hashlib
import importlib.util
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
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


def load_mtc():
    """`scripts/mtc/reference.py`, the Python reference of `Silmaril.Formats.Mtc`."""
    path = Path(__file__).resolve().parents[3] / "scripts" / "mtc" / "reference.py"
    spec = importlib.util.spec_from_file_location("mtc_reference", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


MTC = load_mtc()

# Admission.Codec: big-endian uint64 integers and counts, 32-byte digests, 8-byte magics.
KAIROS_TAG, CHRONOS_TAG = b"KAIROS1\0", b"CHRONOS1"
KAIROS_STORE, CHRONOS_STORE = b"KTRUST1\0", b"CTRUST1\0"


def u64(value):
    return struct.pack(">Q", value)


def label(text):
    return hashlib.sha256(text.encode()).digest()


def kairos_leaf(root, claim, proof, epoch):
    return KAIROS_TAG + root + claim + proof + u64(epoch)


def chronos_leaf(root, policy, not_before, not_after):
    return CHRONOS_TAG + root + policy + u64(not_before) + u64(not_after)


def opt_digest(digest):
    return b"\0" if digest is None else b"\1" + digest


def kairos_store(landmarks, retired, claim):
    """landmarks: (start, stop, root) triples."""
    return (KAIROS_STORE + u64(len(landmarks)) + b"".join(u64(a) + u64(b) + r for a, b, r in landmarks)
            + u64(len(retired)) + b"".join(u64(e) for e in retired) + opt_digest(claim))


def chronos_store(minimum, max_age, landmarks, revoked, policy):
    """landmarks: (start, stop, issued_at, root); revoked: (start, stop) ranges."""
    return (CHRONOS_STORE + u64(minimum) + u64(max_age) + u64(len(landmarks))
            + b"".join(u64(a) + u64(b) + u64(t) + r for a, b, t, r in landmarks)
            + u64(len(revoked)) + b"".join(u64(a) + u64(b) for a, b in revoked) + opt_digest(policy))


def cert(leaf, landmark_idx, leaf_index, proof):
    return leaf + u64(landmark_idx) + u64(leaf_index) + u64(len(proof)) + b"".join(proof)


def inclusion(log, start, stop, index):
    """The draft-06 §4.2 subtree inclusion proof, deepest first, as `Mtc.inclusionProof`."""
    return MTC.path(index - start, log[start:stop])


def admission_files(root_digest, now, epoch=3):
    """Signatureless Kairos and Chronos material admitting `root_digest` at `now`, with the
    variants the differential run refuses. Index 0 of each log is the root's entry."""
    claim, policy = label("upstream: root claim"), label("upstream: policy")
    other = label("upstream: other image")
    klog = [kairos_leaf(root_digest, claim, label("upstream: proof 0"), epoch),
            kairos_leaf(other, label("upstream: library"), label("upstream: proof 1"), epoch),
            kairos_leaf(other, label("upstream: library"), label("upstream: proof 2"), epoch),
            kairos_leaf(root_digest, claim, label("upstream: proof 3"), 1)]
    k_inner, k_outer = (0, 2, MTC.mth(klog[0:2])), (0, 4, MTC.mth(klog[0:4]))
    k_proof = inclusion(klog, 0, 2, 0)
    nb, na, issued = now - 3600, now + 3600, now - 60
    clog = [chronos_leaf(root_digest, policy, nb, na), chronos_leaf(other, policy, nb, na),
            chronos_leaf(other, policy, nb, na)]
    c_head = (0, 3, issued, MTC.mth(clog))
    c_proof = inclusion(clog, 0, 3, 0)
    kc, cc = cert(klog[0], 0, 0, k_proof), cert(clog[0], 0, 0, c_proof)
    flip = lambda data, at: data[:at] + bytes([data[at] ^ 1]) + data[at + 1:]
    return {
        "kairos.store": kairos_store([k_inner], [1], claim),
        "kairos.cert": kc,
        "kairos-coalesced.store": kairos_store([k_inner, k_outer], [1], claim),
        "kairos-coalesced.cert": cert(klog[0], 1, 0,
                                      k_proof + MTC.subtree_proof(0, 2, klog[0:4])),
        "kairos-retired.store": kairos_store([k_inner], [epoch, 1], claim),
        "kairos-mutated.cert": flip(kc, 112 + 24 + 4),
        "chronos.store": chronos_store(0, 600, [c_head], [], policy),
        "chronos.cert": cc,
        "chronos-revoked.store": chronos_store(0, 600, [c_head], [(0, 1)], policy),
        "chronos-pruned.store": chronos_store(1, 600, [c_head], [], policy),
        "chronos-mutated.cert": flip(cc, 88 + 24 + 4),
        "times": {"now": now, "not_before": nb, "not_after": na, "issued_at": issued},
    }


def fixture_admission_files(ok_dir, root):
    """The nine files of `--dump-fixtures DIR/admission`, from the labels and constants of
    `Admission.ExampleDefs` and the digests of the fixture images in `ok_dir`."""
    image = lambda name: hashlib.sha256((ok_dir / root.lstrip("/")).with_name(
        Path(root).name.replace("-root", "-" + name)).read_bytes()).digest()
    r, counter, leaf = image("root"), image("counter"), image("leaf")
    claim = label("storeld example: root returns 7")
    library = label("storeld example: library well-formed")
    proofs = [label(f"storeld example: proof {i}") for i in range(4)]
    policy = label("storeld example: production policy")
    klog = [kairos_leaf(r, claim, proofs[0], 3), kairos_leaf(counter, library, proofs[1], 2),
            kairos_leaf(leaf, library, proofs[2], 2), kairos_leaf(r, claim, proofs[3], 1)]
    k_inner, k_outer = (0, 2, MTC.mth(klog[0:2])), (0, 4, MTC.mth(klog[0:4]))
    k_proof = inclusion(klog, 0, 2, 0)
    clog = [chronos_leaf(d, policy, 1000, 2000) for d in (r, counter, leaf)]
    c_head = (0, 3, 1100, MTC.mth(clog))
    return {
        "kairos.store": kairos_store([k_inner], [1], claim),
        "kairos.cert": cert(klog[0], 0, 0, k_proof),
        "kairos-coalesced.store": kairos_store([k_inner, k_outer], [1], claim),
        "kairos-coalesced.cert": cert(klog[0], 1, 0, k_proof + MTC.subtree_proof(0, 2, klog[0:4])),
        "kairos-retired.store": kairos_store([k_inner], [3, 1], claim),
        "chronos.store": chronos_store(0, 600, [c_head], [(10, 20)], policy),
        "chronos.cert": cert(clog[0], 0, 0, inclusion(clog, 0, 3, 0)),
        "chronos-revoked.store": chronos_store(0, 600, [c_head], [(0, 2), (10, 20)], policy),
        "chronos-pruned.store": chronos_store(1, 600, [c_head], [(10, 20)], policy),
    }


def admission_selftest(pre):
    """The Python encoders reproduce the Lean-encoded fixture files byte for byte."""
    dump = Path(tempfile.mkdtemp(prefix="storeld-admission."))
    try:
        subprocess.run([pre, "--dump-fixtures", str(dump)], check=True, capture_output=True)
        root = next(line.split()[1] for line in (dump / "manifest").read_text().splitlines()
                    if line.startswith("root "))
        expected = fixture_admission_files(dump / "ok", root)
        failures = [name for name, data in expected.items()
                    if (dump / "admission" / name).read_bytes() != data]
        for name in expected:
            print(("FAIL " if name in failures else "ok   ") + f"admission file {name} matches Python")
        return failures
    finally:
        shutil.rmtree(dump)


@contextlib.contextmanager
def installed_fixture(pre):
    """The Phase 3a fixture written at its absolute /nix/store paths, removed afterwards."""
    dump = Path(tempfile.mkdtemp(prefix="storeld-fixture."))
    installed = []
    try:
        subprocess.run([pre, "--dump-fixtures", str(dump)], check=True, capture_output=True)
        manifest = dict(line.split()[:2] for line in (dump / "manifest").read_text().splitlines()
                        if line.startswith("root"))
        for f in (dump / "ok").rglob("*"):
            if f.is_file():
                target = Path("/") / f.relative_to(dump / "ok")
                if target.exists():
                    sys.exit(f"refusing to overwrite {target}")
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(f, target)
                installed.append(target)
        yield {"root": manifest["root"], "pin": manifest["root-sha256"], "dump": dump}
    finally:
        for target in installed:
            target.unlink()
        for target in installed:
            for parent in target.parents:
                if parent in (Path("/nix/store"), Path("/nix"), Path("/")):
                    break
                if parent.exists() and not any(parent.iterdir()):
                    parent.rmdir()
        shutil.rmtree(dump)


def run(cmd, cwd=None, env=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=120)
    status = proc.returncode if proc.returncode >= 0 else 128 - proc.returncode
    return {"cmd": cmd, "status": status, "stdout": proc.stdout, "stderr": proc.stderr}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--preflight", required=True)
    ap.add_argument("--loader")
    ap.add_argument("--root", action="append")
    ap.add_argument("--install-fixture", action="store_true")
    ap.add_argument("--admission-selftest", action="store_true")
    ap.add_argument("--out")
    args = ap.parse_args()
    pre = str(Path(args.preflight).resolve())
    if args.admission_selftest:
        failures = admission_selftest(pre)
        if failures:
            print(f"{len(failures)} admission files differ: " + ", ".join(failures))
            return 1
        print("upstream.py: the Python encoders reproduce the proved admission fixtures")
        return 0
    if not args.loader or not (args.root or args.install_fixture):
        ap.error("--loader and --root or --install-fixture are required "
                 "unless --admission-selftest is given")
    loader = args.loader
    results = {"loader": loader, "loader_sha256": sha256(loader), "positive": [],
               "adversarial": [], "profiles": {}, "admission": []}
    failures = []

    def check(name, ok, detail=""):
        print(("ok   " if ok else "FAIL ") + name + (f"  ({detail})" if detail else ""))
        if not ok:
            failures.append(name)

    with installed_fixture(pre) if args.install_fixture else contextlib.nullcontext() as fixture:
        roots = list(args.root or []) + ([fixture["root"]] if fixture else [])
        # 1. The packed upstream closures, unmodified.
        for root in roots:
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

        # 1b. Kairos + Chronos admission in front of the real loader, for each root.
        adm = Path(tempfile.mkdtemp(prefix="sl-admission.", dir="/tmp"))
        try:
            marker = adm / "loader-ran"
            tracer = adm / "tracing-loader"
            tracer.write_text(f'#!/bin/sh\ntouch "{marker}"\nexec "{loader}" "$@"\n')
            tracer.chmod(0o755)
            for root in roots:
                digest = sha256(root)
                now = int(time.time())
                files = admission_files(hashlib.sha256(Path(root).read_bytes()).digest(), now)
                times = files.pop("times")
                for name, data in files.items():
                    (adm / name).write_bytes(data)
                raw = run([loader, "--verify", "--stats", root])

                def admitted(name, ks, kc, cs, cc, at, expect, reason=""):
                    if marker.exists():
                        marker.unlink()
                    flags = ["--kairos-store", str(adm / ks), "--kairos-cert", str(adm / kc),
                             "--chronos-store", str(adm / cs), "--chronos-cert", str(adm / cc)]
                    if at is not None:
                        flags += ["--now", str(at)]
                    wrapped = run([pre, "--stats", "--loader", str(tracer), "--root-sha256", digest,
                                   *flags, "--", root])
                    started = marker.exists()
                    results["admission"].append({"root": root, "case": name, "times": times,
                                                 "preflight": wrapped, "loader_started": started})
                    if expect == "run":
                        ok = (started and wrapped["status"] == raw["status"]
                              and wrapped["stdout"] == raw["stdout"])
                    else:
                        ok = (wrapped["status"] == expect and not started
                              and reason in wrapped["stderr"])
                    check(f"admission {name} for {root}: preflight {wrapped['status']}"
                          f"{' (loader started)' if started else ''}", ok, reason)

                k, c = ("kairos.store", "kairos.cert"), ("chronos.store", "chronos.cert")
                admitted("admitted", *k, *c, now, "run")
                admitted("admitted at the wall clock", *k, *c, None, "run")
                admitted("coalesced Kairos landmark", "kairos-coalesced.store",
                         "kairos-coalesced.cert", *c, now, "run")
                admitted("retired Kairos epoch", "kairos-retired.store", "kairos.cert", *c, now, 126,
                         "kairos: retired epoch 3")
                admitted("expired Chronos entry", *k, *c, times["not_after"], 126, "chronos: expired")
                admitted("Chronos entry not yet valid", *k, *c, times["not_before"] - 1, 126,
                         "chronos: not yet valid")
                admitted("future Chronos landmark", *k, *c, times["issued_at"] - 1, 126,
                         "chronos: future landmark")
                admitted("stale Chronos landmark", *k, *c, times["issued_at"] + 601, 126,
                         "chronos: stale landmark")
                admitted("revoked Chronos index", *k, "chronos-revoked.store", "chronos.cert", now, 126,
                         "chronos: revoked index 0")
                admitted("pruned Chronos index", *k, "chronos-pruned.store", "chronos.cert", now, 126,
                         "chronos: pruned index 0 < 1")
                admitted("mutated Kairos sibling", "kairos.store", "kairos-mutated.cert", *c, now, 126,
                         "kairos: inclusion proof does not reach the landmark")
                admitted("mutated Chronos sibling", *k, "chronos.store", "chronos-mutated.cert", now,
                         126, "chronos: inclusion proof does not reach the landmark")
                admitted("certs swapped across planes", "kairos.store", "chronos.cert",
                         "chronos.store", "kairos.cert", now, 126, "(it is a Chronos cert)")
        finally:
            shutil.rmtree(adm)

        # 2. Mutations of a scratch copy of the first --root and its first dependency (the
        # fixture runs other checks in section 3).
        if args.root:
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
        if fixture:
            root, pin, dump = fixture["root"], fixture["pin"], fixture["dump"]
            raw = run([loader, "--verify", "--stats", root])
            wrapped = run([pre, "--stats", "--loader", loader, "--root-sha256", pin, "--", root])
            results["fixture"] = {"root": root, "sha256": pin, "raw": raw, "preflight": wrapped}
            check(f"Phase 3a fixture through the real loader: raw {raw['status']}, "
                  f"preflight {wrapped['status']}", raw["status"] == wrapped["status"] == 7)
            # The proved Phase 4c admission files, at the fixture's time and after expiry.
            a = dump / "admission"
            planes = ["--kairos-store", str(a / "kairos.store"), "--kairos-cert",
                      str(a / "kairos.cert"), "--chronos-store", str(a / "chronos.store"),
                      "--chronos-cert", str(a / "chronos.cert")]
            admitted = run([pre, "--stats", "--loader", loader, "--root-sha256", pin, *planes,
                            "--now", "1500", "--", root])
            expired = run([pre, "--stats", "--loader", loader, "--root-sha256", pin, *planes,
                           "--now", "2000", "--", root])
            results["fixture"]["admitted"] = admitted
            results["fixture"]["expired"] = expired
            check(f"Phase 4c proved admission files through the real loader: "
                  f"preflight {admitted['status']}",
                  admitted["status"] == raw["status"] == 7 and admitted["stdout"] == raw["stdout"])
            check(f"Phase 4c proved files after expiry: preflight {expired['status']}",
                  expired["status"] == 126 and "chronos: expired" in expired["stderr"])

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
