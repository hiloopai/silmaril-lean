#!/usr/bin/env python3
"""Verify the public Milawa source and fixture pins, then run the Lean replay."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Isolated Python keeps the script directory off sys.path.
sys.path.insert(0, str(HERE))


def verified_bytes(pin, path):
    if path is None:
        with urlopen(pin["url"], timeout=30) as stream:
            data = stream.read(pin["bytes"] + 1)
    else:
        with path.open("rb") as stream:
            data = stream.read(pin["bytes"] + 1)
    if len(data) != pin["bytes"] or hashlib.sha256(data).hexdigest() != pin["sha256"]:
        raise ValueError(f"size or SHA-256 mismatch for {path or pin['url']}")
    return data


def print_fingerprints(path):
    state = hashlib.sha256()
    theorems = hashlib.sha256(b'["milawa-level1-theorems-v1"]\n')
    with path.open("rb") as receipt:
        for line in receipt:
            state.update(line)
            if line.startswith(b'["theorem",'):
                theorems.update(line)
    print(f"state SHA-256 (milawa-level1-state-v1): {state.hexdigest()}")
    print(f"theorems SHA-256 (milawa-level1-theorems-v1): {theorems.hexdigest()}")


def run_reconstruction(source, args, pins, directory):
    tool = importlib.util.spec_from_file_location("reconstruction", HERE / "reconstruction.py")
    reconstruction = importlib.util.module_from_spec(tool)
    tool.loader.exec_module(reconstruction)
    manifest = verified_bytes(pins["firstSwitchManifest"], args.manifest)
    stages = reconstruction.STAGES
    level8 = args.level8_through is not None
    sixth_switch = args.sixth_switch or level8
    level7 = args.level7_through is not None or sixth_switch
    level6 = args.fifth_switch or args.level6_through is not None or level7
    fourth_switch = args.fourth_switch or level6
    level5 = fourth_switch or args.level5_through is not None
    third_switch = args.third_switch or level5
    level4 = third_switch or args.level4_through is not None
    second_switch = args.second_switch or level4
    if args.level3_through is not None or second_switch:
        manifest += verified_bytes(pins["level3Manifest"], args.level3_manifest)
        stages += ("level3",)
    records, table, blocked = reconstruction.stage_prefix(
        args.reconstructed.resolve(), manifest, directory, min(args.through, 5658), stages)
    mode = "--reconstructed"
    if args.first_switch or args.level3_through is not None or second_switch:
        if blocked:
            print(f"blocked {blocked}", file=sys.stderr, flush=True)
            return 1
        switch_spec = importlib.util.spec_from_file_location("first_switch", HERE / "first_switch.py")
        first_switch = importlib.util.module_from_spec(switch_spec)
        switch_spec.loader.exec_module(first_switch)
        first_switch.stage_controls(directory, records[:4612])
        if second_switch:
            import second_switch as controls
            controls.stage_controls(directory, records, first_switch.check_digest)
            mode = "--second-switch"
            if level4:
                from level4_prefix import stage_level4, stage_switch
                suffix, level4_table = stage_level4(
                    args.reconstructed.resolve(), args.level4_audit.resolve(), directory, min(args.through, 6822))
                records.extend(suffix)
                mode = "--level4-prefix"
                if third_switch:
                    records.append(stage_switch(args.level4_audit.resolve(), directory, records))
                    mode = "--third-switch"
                    if level5:
                        from level5_prefix import stage_fourth_switch, stage_level5
                        suffix, level5_table = stage_level5(
                            args.reconstructed.resolve(), args.level5_audit.resolve(), directory,
                            [line for line, _ in records], min(args.through, 8098))
                        records.extend(suffix)
                        table.update(level5_table)
                        mode = "--level5-prefix"
                        if fourth_switch:
                            records.append(stage_fourth_switch(args.level5_audit.resolve(), directory, records))
                            mode = "--fourth-switch"
                            if level6:
                                from level6_prefix import stage_fifth_switch, stage_level6
                                suffix, level6_table = stage_level6(
                                    args.reconstructed.resolve(), args.level6_audit.resolve(), directory,
                                    [line for line, _ in records], min(args.through, 8556))
                                records.extend(suffix)
                                table.update(level6_table)
                                mode = "--level6-prefix"
                                if args.fifth_switch or level7:
                                    records.append(stage_fifth_switch(
                                        args.level6_audit.resolve(), directory, records))
                                    mode = "--fifth-switch"
                                    if level7:
                                        from level7_prefix import FIDELITY, generate_recipes, stage_level7, stage_sixth_switch
                                        milawa = args.reconstructed.resolve()
                                        audit7 = args.level7_audit.resolve()
                                        last = FIDELITY if sixth_switch else args.through
                                        suffix, level7_table = stage_level7(
                                            milawa, audit7, directory, [line for line, _ in records], last)
                                        generate_recipes(milawa, directory, 8558, last)
                                        records.extend(suffix)
                                        table.update(level7_table)
                                        mode = "--level7-prefix"
                                        if sixth_switch:
                                            records.append(stage_sixth_switch(audit7, directory, records))
                                            mode = "--sixth-switch"
                table.update(level4_table)
                (directory / "history.events").write_bytes(b"".join(line for line, _ in records))
                if level8:
                    from level8_prefix import stage_level8, generate_recipes
                    milawa = args.reconstructed.resolve()
                    suffix, level8_table = stage_level8(milawa, args.level8_audit.resolve(), directory,
                                                       [line for line, _ in records], args.through)
                    generate_recipes(milawa, directory, args.through, args.level8_jobs or 1)
                    records.extend(suffix)
                    table.update(level8_table)
                    mode = "--level8-prefix"
        else:
            mode = "--first-switch" if args.first_switch else "--level3-prefix"
    result = subprocess.run(
        ["lake", "--no-cache", "exe", "milawa-admission", str(source),
         mode, str(directory)],
        cwd=ROOT, check=False, stderr=subprocess.PIPE,
    )
    sys.stderr.buffer.write(result.stderr)
    rejected = re.search(rb"^blocked (\d+):", result.stderr, re.M)
    if rejected:
        index = int(rejected[1])
        print(reconstruction.event_receipt(index, *records[index - 1], table),
              file=sys.stderr, flush=True)
    if result.returncode != 0:
        return result.returncode
    if blocked:
        print(f"blocked {blocked}", file=sys.stderr)
        return 1
    print_fingerprints(directory / "state-receipt.jsonl")
    print(f"last verified input: {reconstruction.event_receipt(args.through, *records[-1], table)}")
    return 0

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", type=Path, help="use a local copy of the pinned milawa2.lsp")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--events", type=Path, help="use a local copy of the pinned 100.events")
    inputs.add_argument("--prefix", type=Path, help="use the exact first 2622 bytes of the pinned 100.events")
    inputs.add_argument("--reconstructed", type=Path,
                        help="local Milawa source tree containing the pinned #5772 Proofs indexes and files")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--first-switch", action="store_true",
                       help="check the pinned first switch and its control cases")
    modes.add_argument("--second-switch", action="store_true",
                       help="check the pinned second switch and the restricted successor control")
    modes.add_argument("--through", type=int, help="last pre-switch event to attempt in the reconstruction")
    modes.add_argument("--level3-through", type=int,
                       help="replay from the seed through a Level 3 record in 4613..5657")
    modes.add_argument("--level4-through", type=int,
                       help="check the repaired Level 4 stream to an event in 5659..6822")
    modes.add_argument("--third-switch", action="store_true",
                       help="check the exact 6823 switch and the Level 4 control")
    modes.add_argument("--level5-through", type=int,
                       help="check the Level 5 source prefix under Level 4 in 6824..8098")
    modes.add_argument("--fourth-switch", action="store_true",
                       help="check the exact 8099 switch and identical Level 5 control")
    modes.add_argument("--level6-through", type=int,
                       help="check original Level 6 records under Level 5 in 8100..8556")
    modes.add_argument("--fifth-switch", action="store_true",
                       help="check the exact 8557 switch and identical Level 6 control")
    modes.add_argument("--level7-through", type=int,
                       help="check the original Level 7 prefix under Level 6 in 8558..9389")
    modes.add_argument("--sixth-switch", action="store_true",
                       help="check the exact 9390 switch and identical Level 7 control")
    modes.add_argument("--level8-through", type=int,
                       help="check the original Level 8 prefix under Level 7 in 9391..10628")
    parser.add_argument("--level8-audit", type=Path, help="local audit output from #6639")
    parser.add_argument("--level8-jobs", type=int, help="parallel source recipe workers for --level8-through")
    parser.add_argument("--level7-audit", type=Path, help="local audit output from #6508")
    parser.add_argument("--level6-audit", type=Path, help="local audit output from #6402")
    parser.add_argument("--level5-audit", type=Path, help="local audit output from #6258")
    parser.add_argument("--level4-audit", type=Path, help="local audit output from #6137")
    parser.add_argument("--manifest", type=Path, help="use a local copy of the pinned #5772 manifest")
    parser.add_argument("--level3-manifest", type=Path, help="use a local copy of the pinned #5891 manifest")
    parser.add_argument("--admission", action="store_true",
                        help="check the consecutive Level 1 history in the full 100.events mirror")
    args = parser.parse_args()
    level8 = args.level8_through is not None
    level7 = args.level7_through is not None or args.sixth_switch or level8
    level6 = args.fifth_switch or args.level6_through is not None or level7
    level5 = args.level5_through is not None or args.fourth_switch or level6
    level4 = args.level4_through is not None or args.third_switch or level5
    if args.level3_manifest is not None and not (
            args.level3_through is not None or args.second_switch or level4):
        parser.error("--level3-manifest requires a replay mode that includes Level 3")
    if (args.level4_audit is not None) != level4:
        parser.error("--level4-audit is required for Level 4 and later replay modes")
    if (args.level5_audit is not None) != level5:
        parser.error("--level5-audit is required for Level 5 and later replay modes")
    if (args.level7_audit is not None) != level7:
        parser.error("--level7-audit is required exactly with --level7-through, --sixth-switch or --level8-through")
    if (args.level8_audit is not None) != level8:
        parser.error("--level8-audit is required exactly with --level8-through")
    if args.level8_jobs is not None and (not level8 or args.level8_jobs < 1):
        parser.error("--level8-jobs requires --level8-through and a positive count")
    if (args.level6_audit is not None) != level6:
        parser.error("--level6-audit is required for Level 6 and later replay modes")
    if args.first_switch:
        if args.reconstructed is None:
            parser.error("--first-switch requires --reconstructed")
        args.through = 4612
    elif args.second_switch:
        if args.reconstructed is None:
            parser.error("--second-switch requires --reconstructed")
        args.through = 5658
    elif args.third_switch:
        if args.reconstructed is None:
            parser.error("--third-switch requires --reconstructed")
        args.through = 6823
    elif args.fifth_switch:
        if args.reconstructed is None:
            parser.error("--fifth-switch requires --reconstructed")
        args.through = 8557
    elif args.sixth_switch:
        if args.reconstructed is None:
            parser.error("--sixth-switch requires --reconstructed")
        args.through = 9390
    elif level8:
        if args.reconstructed is None or not 9391 <= args.level8_through <= 10628:
            parser.error("--level8-through requires --reconstructed and an event in 9391..10628")
        args.through = args.level8_through
    elif level7:
        if args.reconstructed is None or not 8558 <= args.level7_through <= 9389:
            parser.error("--level7-through requires --reconstructed and an event in 8558..9389")
        args.through = args.level7_through
    elif level6:
        if args.reconstructed is None or not 8100 <= args.level6_through <= 8556:
            parser.error("--level6-through requires --reconstructed and an event in 8100..8556")
        args.through = args.level6_through
    elif args.fourth_switch:
        if args.reconstructed is None:
            parser.error("--fourth-switch requires --reconstructed")
        args.through = 8099
    elif args.level5_through is not None:
        if args.reconstructed is None or not 6824 <= args.level5_through <= 8098:
            parser.error("--level5-through requires --reconstructed and an event in 6824..8098")
        args.through = args.level5_through
    elif args.level4_through is not None:
        if args.reconstructed is None or not 5659 <= args.level4_through <= 6822:
            parser.error("--level4-through requires --reconstructed and an event in 5659..6822")
        args.through = args.level4_through
    elif args.level3_through is not None:
        if args.reconstructed is None or not 4613 <= args.level3_through <= 5657:
            parser.error("--level3-through requires --reconstructed and an event in 4613..5657")
        args.through = args.level3_through
    elif args.reconstructed is not None:
        if args.through is None or not 1 <= args.through <= 4611:
            parser.error("--reconstructed needs --through in the range 1..4611")
    elif args.through is not None or args.manifest is not None:
        parser.error("--through and --manifest require --reconstructed")
    if args.admission and args.prefix is not None:
        parser.error("--admission requires the full mirror")

    pins = json.loads((HERE / "sources.json").read_text(encoding="utf-8"))
    try:
        kernel = verified_bytes(pins["kernel"], args.kernel)
        if args.reconstructed is None:
            events = (verified_bytes(pins["prefix"], args.prefix) if args.prefix is not None
                      else verified_bytes(pins["events"], args.events))
    except (OSError, ValueError) as error:
        parser.exit(1, f"milawa replay: {error}\n")

    with tempfile.TemporaryDirectory(prefix="milawa-replay-") as directory:
        source = Path(directory) / "milawa2.lsp"
        source.write_bytes(kernel)
        if args.reconstructed is not None:
            try:
                return run_reconstruction(source, args, pins, Path(directory))
            except (KeyError, OSError, ValueError) as error:
                parser.exit(1, f"milawa reconstruction: {error}\n")
        fixture = Path(directory) / "inline.events"
        # Lean receives the verified bytes of both inputs directly.
        fixture.write_bytes(events)
        result = subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             "--run", str(HERE / ("MilawaAdmission.lean" if args.admission else "Replay.lean")),
             str(source), str(fixture)],
            cwd=ROOT,
            check=False,
            capture_output=args.admission,
        )
        if args.admission:
            sys.stdout.buffer.write(result.stdout)
            sys.stderr.buffer.write(result.stderr)
            blocked = re.search(rb"^blocked \d+ \[(\d+),(\d+)\)", result.stderr, re.M)
            if blocked:
                start, stop = map(int, blocked.groups())
                # This pinned mirror is ASCII. The range includes the leading record whitespace.
                segment = events[start:stop]
                print(f"blocked input range SHA-256: {hashlib.sha256(segment).hexdigest()}",
                      file=sys.stderr, flush=True)
        return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
