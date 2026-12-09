#!/usr/bin/env python3
"""Measure matched Lean slice checks against one raw input on Linux."""

import argparse
from contextlib import suppress
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess
import sys
import time


REPO = Path(__file__).resolve().parents[2]
SECTORS = (512, 1024, 4096)
FIXED_RANGES = {
    "aligned-512": (512, 512),
    "unaligned-512": (513, 512),
    "elf-magic": (0, 4),
    "elf-machine": (18, 2),
    "elf-entry": (24, 8),
    "elf-program-offset": (32, 8),
    "elf-section-offset": (40, 8),
    "cross-all": (4093, 8),
    "no-op": (4096, 0),
}
CASE_NAMES = (*FIXED_RANGES, "zero", "padding")
LABEL = re.compile(r"[a-zA-Z][a-zA-Z0-9_-]*")
LEAN_NAME = re.compile(r"[a-zA-Z_][a-zA-Z0-9_']*(?:\.[a-zA-Z_][a-zA-Z0-9_']*)*")
TIME_ROW = re.compile(r"^\t(.+) (\d+(?:\.\d+)?(?:e[+-]?\d+)?)(ms|s)$", re.MULTILINE)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@dataclass(frozen=True)
class Slice:
    name: str
    offset: int
    length: int
    expected: str

    def blocks(self, block_bytes):
        if self.length == 0:
            return 0
        last_byte = self.offset + self.length - 1
        return last_byte // block_bytes - self.offset // block_bytes + 1


@dataclass(frozen=True)
class Binding:
    imports: tuple[str, ...]
    reader: str
    sources: tuple[Path, ...]
    oleans: tuple[Path, ...]

    @classmethod
    def load(cls, obj):
        imports = strings(obj["imports"], "imports")
        reader = obj["reader"]
        for name in (*imports, reader):
            if not isinstance(name, str) or not LEAN_NAME.fullmatch(name):
                raise ValueError(f"invalid Lean module or declaration name {name!r}")
        return cls(imports, reader, tuple(map(Path, strings(obj["sources"], "sources"))),
                   tuple(map(Path, strings(obj["oleans"], "oleans"))))


def strings(value, label):
    if not isinstance(value, list) or not value or not all(isinstance(s, str) and s for s in value):
        raise ValueError(f"{label} must be a nonempty array of strings")
    return tuple(value)


def natural(value, label):
    if type(value) is not int or value < 0:
        raise ValueError(f"{label} must be a nonnegative integer")
    return value


def positive_arg(value):
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return number


def load_matrix(config, args):
    variants = {natural(item["sector_bytes"], "sector_bytes"): item for item in config["variants"]}
    if set(variants) != set(SECTORS) or len(config["variants"]) != len(SECTORS):
        raise ValueError(f"expected exactly one variant per sector size {SECTORS}")
    geometry = {(natural(item["leaf_bytes"], "leaf_bytes"), natural(item["fanout"], "fanout"))
                for item in variants.values()}
    if len(geometry) != 1:
        raise ValueError("variants must share a leaf byte target and fanout")
    leaf_bytes, fanout = geometry.pop()
    if leaf_bytes == 0 or leaf_bytes % max(SECTORS) or fanout < 2:
        raise ValueError("leaf_bytes must be a positive multiple of 4096 and fanout at least two")
    sectors = args.sector or SECTORS
    profiles = args.profile or sorted(variants[sectors[0]]["profiles"])
    if not profiles or any(not LABEL.fullmatch(profile) for profile in profiles):
        raise ValueError("profile names must match [a-zA-Z][a-zA-Z0-9_-]*")
    matrix = {}
    for sector in sectors:
        item = variants[sector]
        if not isinstance(item["topology"], dict) or not item["topology"]:
            raise ValueError(f"sector {sector} needs a topology object")
        if not args.profile and set(profiles) != set(item["profiles"]):
            raise ValueError("variants must offer the same profiles or be scoped with --profile")
        for profile in profiles:
            choices = item["profiles"][profile]
            for case in args.case or CASE_NAMES:
                binding = choices[case] if case in choices else choices["default"]
                matrix.setdefault(case, {})[sector, profile] = Binding.load(binding)
    return variants, leaf_bytes, fanout, matrix


def read_cases(path, config, case_names):
    with path.open("rb") as raw:
        size = os.fstat(raw.fileno()).st_size
        digest = hashlib.file_digest(raw, "sha256").hexdigest()
        if config.get("input_sha256", digest) != digest:
            raise ValueError("input SHA-256 differs from the configuration")
        cases = []
        for name in case_names:
            if name in FIXED_RANGES:
                offset, length = FIXED_RANGES[name]
            else:
                offset = natural(config[name]["offset"], f"{name} offset")
                length = natural(config[name]["length"], f"{name} length")
                if length == 0:
                    raise ValueError(f"{name} needs a nonempty byte range")
            if offset + length > size:
                raise ValueError(f"{name} extends beyond the input file")
            raw.seek(offset)
            expected = 0
            if name in ("zero", "padding"):
                remaining = length
                while remaining:
                    chunk_size = min(remaining, 1024 * 1024)
                    chunk = raw.read(chunk_size)
                    if len(chunk) != chunk_size:
                        raise ValueError(f"short read of {name}")
                    if chunk.count(0) != chunk_size:
                        raise ValueError(f"{name} contains nonzero input bytes")
                    remaining -= chunk_size
            else:
                window = raw.read(length)
                if len(window) != length:
                    raise ValueError(f"short read of {name}")
                expected = int.from_bytes(window, "little")
            cases.append(Slice(name, offset, length, hex(expected)))
    return {"path": str(path), "bytes": size, "sha256": digest}, cases


def header(imports):
    return "module\n" + "".join(f"public import {name}\n" for name in imports) + "\n"


def inventory(sources, oleans):
    source_bytes = {str(path): path.stat().st_size for path in dict.fromkeys(sources)}
    olean_bytes = {str(path): path.stat().st_size for path in dict.fromkeys(oleans)}
    companions = {}
    for olean in olean_bytes:
        for suffix in ("private", "server"):
            part = Path(f"{olean}.{suffix}")
            if part.is_file():
                companions[str(part)] = part.stat().st_size
    return {"sources": source_bytes, "oleans": olean_bytes, "olean_companions": companions,
            "source_bytes": sum(source_bytes.values()), "olean_bytes": sum(olean_bytes.values()),
            "olean_companion_bytes": sum(companions.values())}


class Run:
    def __init__(self, args, rows):
        self.args = args
        self.rows = rows
        self.failed = False

    def record(self, row):
        print(json.dumps(row, sort_keys=True), file=self.rows, flush=True)
        self.failed |= row["status"] != "ok"

    def measure(self, argv, folder, label, env, timeout):
        log = folder / f"{label}.log"
        timing = folder / f"{label}.time"
        command = [self.args.gnu_time, "-f", "%e %M", "-o", str(timing), "--", *argv]
        env = dict(env, LC_ALL="C")
        with log.open("wb") as output:
            started = time.perf_counter()
            with subprocess.Popen(command, cwd=REPO, env=env, stdout=output,
                                  stderr=subprocess.STDOUT, start_new_session=True) as child:
                try:
                    exit_code = child.wait(timeout=timeout)
                    status = "ok" if exit_code == 0 else "error"
                except subprocess.TimeoutExpired:
                    with suppress(ProcessLookupError):
                        os.killpg(child.pid, signal.SIGKILL)
                    exit_code = child.wait()
                    status = "timeout"
            wall = time.perf_counter() - started
        times = timing.read_text().splitlines() if timing.is_file() else []
        measured = re.fullmatch(r"(\d+(?:\.\d+)?) (\d+)", times[-1]) if times else None
        return {"status": status, "wall_seconds": float(measured[1]) if measured else wall,
                "exit_code": exit_code, "peak_rss_kib": int(measured[2]) if measured else None,
                "log": str(log.relative_to(self.args.output)), "argv": argv}

    def lean(self, tag, source, audit=False, import_roots=()):
        args = self.args
        folder = source.parent
        olean = source.with_suffix(".olean")
        roots = (folder, *import_roots)
        lean_path = [str(root) for root in roots]
        if os.environ.get("LEAN_PATH"):
            lean_path.append(os.environ["LEAN_PATH"])
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(lean_path))
        argv = [args.lean, "-j1", f"-M{args.memory_mib}", f"--root={folder}",
                "-DwarningAsError=true", "-DautoImplicit=false", "-DElab.async=false",
                f"-DmaxHeartbeats={args.heartbeats}", f"-DmaxRecDepth={args.rec_depth}"]
        if not audit:
            argv += ["-Dprofiler=true", "-Dprofiler.threshold=1000000000"]
            argv += ["-o", str(olean)]
        argv += [str(source)]
        row = self.measure(argv, folder, source.stem, env, args.timeout)
        log = (args.output / row["log"]).read_text(errors="replace")
        row.update(tag)
        row["generated"] = inventory((source,), (olean,) if olean.is_file() else ())
        if not audit:
            row["lean_profile_seconds"] = {
                key: float(value) / (1000 if unit == "ms" else 1)
                for key, value, unit in TIME_ROW.findall(log)
            }
        else:
            match = re.search(r"^'HddBench\.reused' (does not depend on any axioms|"
                              r"depends on axioms: \[([^\]]*)\])$", log, re.MULTILINE)
            axioms = None if match is None else (match[2].split(", ") if match[2] else [])
            row["axioms"] = axioms
            if row["status"] == "ok" and (axioms is None or set(axioms) - ALLOWED_AXIOMS):
                row["status"] = "axiom-audit-failed"
        self.record(row)
        return row["status"] == "ok"

    def ingest(self, sector, config):
        folder = self.args.output / f"sector-{sector}" / "ingest"
        folder.mkdir(parents=True)
        steps = config.get("ingest")
        if not isinstance(steps, list) or not steps:
            raise ValueError(f"--ingest needs at least one command for sector {sector}")
        for index, step in enumerate(steps, 1):
            argv = strings(step["argv"], "ingest argv")
            row = self.measure(list(argv), folder, f"step-{index}", os.environ,
                               self.args.ingest_timeout)
            row.update(phase="ingest", sector_bytes=sector, step=step["name"])
            self.record(row)
            if row["status"] != "ok":
                return False
        return True

    def proof(self, folder, imports, fact, tag, import_roots=()):
        folder.mkdir(parents=True)
        phases = (
            ("import", "HddBenchImport", header(imports)),
            ("first-proof", "HddBenchFirst", header(imports) +
             f"public theorem HddBench.checked : {fact} := by decide +kernel\n"),
            ("proof-import", "HddBenchProofImport", header(("HddBenchFirst",))),
            ("reuse", "HddBenchReuse", header(("HddBenchFirst",)) +
             f"public theorem HddBench.reused : {fact} := HddBench.checked\n"),
            ("audit", "HddBenchAudit", header(("HddBenchReuse",)) +
             "#print axioms HddBench.reused\n"),
        )
        for phase, module, contents in phases:
            source = folder / f"{module}.lean"
            source.write_text(contents)
            if not self.lean(dict(tag, phase=phase), source, audit=phase == "audit",
                             import_roots=import_roots):
                break

    def wide_nat(self, sector):
        folder = self.args.output / f"sector-{sector}" / "wide-nat"
        folder.mkdir(parents=True)
        # The high bit is set, so width describes the actual Nat bit length.
        operand = int.from_bytes(b"\xa5" * sector, "little")
        shift_bits, mask_bits = 24, 512
        mask = (1 << mask_bits) - 1
        source = folder / "HddBenchOperands.lean"
        source.write_text(header(()) + f"@[expose] public def HddBench.operand : Nat := {operand:#x}\n"
                          f"@[expose] public def HddBench.mask : Nat := {mask:#x}\n")
        tag = {"sector_bytes": sector, "operand_bits": operand.bit_length(),
               "shift_bits": shift_bits, "mask_bits": mask_bits}
        if not self.lean(dict(tag, phase="wide-operands"), source):
            return
        facts = {
            "wide-shift": f"(HddBench.operand >>> {shift_bits}) = {operand >> shift_bits:#x}",
            "wide-mask": f"(HddBench.operand &&& HddBench.mask) = {operand & mask:#x}",
        }
        for sample in range(1, self.args.samples + 1):
            for case, fact in facts.items():
                self.proof(folder / case / f"sample-{sample}", ("HddBenchOperands",), fact,
                           dict(tag, case=case, sample=sample), import_roots=(folder,))


def main(args):
    config = json.loads(args.config.read_text())
    variants, leaf_bytes, fanout, matrix = load_matrix(config, args)
    artifact, cases = read_cases(args.input.resolve(), config, args.case or CASE_NAMES)
    lean_version = subprocess.check_output([args.lean, "--version"], cwd=REPO, text=True,
                                           timeout=args.timeout).strip()
    args.output = args.output.resolve()
    args.output.mkdir(parents=True)
    metadata = {"schema": 1, "input": artifact, "configuration": config, "lean": lean_version,
                "host": platform.platform(), "leaf_bytes": leaf_bytes, "fanout": fanout,
                "options": vars(args), "cases": [vars(case) for case in cases]}
    (args.output / "run.json").write_text(json.dumps(metadata, indent=2, default=str) + "\n")
    with (args.output / "measurements.jsonl").open("w") as rows:
        run = Run(args, rows)
        sectors = args.sector or SECTORS
        ready = {sector for sector in sectors if not args.ingest or run.ingest(sector, variants[sector])}
        for sample in range(1, args.samples + 1):
            for case in cases:
                for (sector, profile), binding in matrix[case.name].items():
                    if sector not in ready:
                        continue
                    folder = args.output / f"sector-{sector}" / profile / case.name / f"sample-{sample}"
                    fact = f"{binding.reader} {case.offset} {case.length} = some {case.expected}"
                    tag = {"sector_bytes": sector, "profile": profile, "case": case.name, "sample": sample,
                           "offset": case.offset, "length": case.length, "expected_nat_hex": case.expected,
                           "sector_blocks": case.blocks(sector), "leaf_target_blocks": case.blocks(leaf_bytes),
                           "topology": variants[sector]["topology"], "imports": binding.imports,
                           "artifacts": inventory(binding.sources, binding.oleans)}
                    run.proof(folder, binding.imports, fact, tag)
        if args.wide_nat:
            for sector in sectors:
                run.wide_nat(sector)
    print(args.output / "measurements.jsonl")
    return int(run.failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="new directory for results and logs")
    parser.add_argument("--case", action="append", choices=CASE_NAMES)
    parser.add_argument("--sector", action="append", type=int, choices=SECTORS)
    parser.add_argument("--profile", action="append")
    parser.add_argument("--samples", type=positive_arg, default=1)
    parser.add_argument("--timeout", type=positive_arg, default=60, help="seconds per Lean process")
    parser.add_argument("--ingest", action="store_true", help="execute configured ingest commands")
    parser.add_argument("--ingest-timeout", type=positive_arg, default=120, help="seconds per ingest step")
    parser.add_argument("--heartbeats", type=positive_arg, default=1000000)
    parser.add_argument("--memory-mib", type=positive_arg, default=2048)
    parser.add_argument("--rec-depth", type=positive_arg, default=4096)
    parser.add_argument("--wide-nat", action="store_true", help="also measure standalone Nat shifts and masks")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--gnu-time", default="/usr/bin/time")
    options = parser.parse_args()
    for option in ("case", "sector", "profile"):
        values = getattr(options, option)
        if values is not None:
            setattr(options, option, tuple(dict.fromkeys(values)))
    try:
        sys.exit(main(options))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
