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
        raise ValueError((actual, result["source"], result["target"]))
    return dict(program=program, context=context, result=actual)


if __name__ == "__main__":
    src, dest = sys.argv[1:]
    request = json.loads(
        Path(src).read_text(),
        object_pairs_hook=unique,
        parse_float=invalid,
        parse_constant=invalid,
    )
    Path(dest).write_text(json.dumps(translate(request), indent=2) + "\n")
