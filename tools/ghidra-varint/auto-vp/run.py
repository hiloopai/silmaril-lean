import argparse
import json
import subprocess
import sys
from pathlib import Path

import engine
from lower import Builder


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def invalid(x):
    raise ValueError("expected natural number")


def translate(request):
    lean = subprocess.run(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            str(Path(__file__).with_name("Main.lean")),
        ],
        input=json.dumps(request, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=True,
    )
    result = json.loads(lean.stdout)
    if any(v > engine.MASK for v in request["guest"].values()):
        raise ValueError("guest slots must be words")
    program = [
        Builder(engine.ram.getSpaceID(), engine.userop).lower(b)
        for b in result["blocks"]
    ]
    context = {k: v for k, v in request.items() if k != "blocks"}
    actual = engine.execute(program, context)
    if not actual == result["source"] == result["target"]:
        raise ValueError(
            f"execution mismatch: Ghidra={actual}, Lean source={result['source']}, Lean target={result['target']}"
        )
    return dict(program=program, context=context, result=actual)


def export(request, dest, require_success):
    out = translate(request)
    dest.write_text(json.dumps(out, indent=2) + "\n")
    if request.get("expected") == []:
        print(
            "Calls: no work performed (initial expected stack is empty). "
            "Successful execution requires at least one block in strict mode.",
            file=sys.stderr,
        )
        return 1 if require_success else 0
    if "error" in out["result"]:
        profile = "Calls" if "expected" in request else "base VEX"
        print(
            f"{profile}: all three executions agree on a source fault: "
            + json.dumps(out["result"]["error"]),
            file=sys.stderr,
        )
        return 1 if require_success else 0
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Compare Lean source, Lean target and Ghidra executions."
    )
    parser.add_argument("src", type=Path)
    parser.add_argument("dest", type=Path)
    parser.add_argument(
        "--require-success",
        action="store_true",
        help="fail on an agreed fault or empty initial Calls stack (still save the artifact)",
    )
    args = parser.parse_args(argv)
    request = json.loads(
        args.src.read_text(),
        object_pairs_hook=unique,
        parse_float=invalid,
        parse_constant=invalid,
    )
    return export(request, args.dest, args.require_success)


if __name__ == "__main__":
    raise SystemExit(main())
