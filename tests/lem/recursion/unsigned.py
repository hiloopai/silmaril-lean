"""Check the unsigned kernel fixtures and compare pinned HOL4 and Isabelle output."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from check import REV, URL, fetch, run

MODULE = "Silmaril.Logic.Lem.Recursion.Source.Unsigned.Tests"

# Full definition files for the three groups and both claims of the importing client.
EXPECTED = {
    "parityScript.sml": "e4d539556f72adc6b74ae0317c2c2aba143fc2b940fab5f6a9ef9a0401d8906f",
    "Parity.thy": "2340c0be318ac86e88b08196b9fab9c7e31918826e783edc9a5632dca932a5c7",
    "clientAuxiliaryScript.sml": "a49d87e47be2a32cff4d71c30bad808efb919a84f75dc6b2f4ffb239520a3640",
    "ClientAuxiliary.thy": "954fd58e234b4e2f5b319fb59b4e6b3ea934d56e69d02383310d233df3b0e0c9",
    "mixedScript.sml": "58a4995650d4dc0ea7d4c9044f468a8a771d1729ffdae1239624fbc426094a77",
    "Mixed.thy": "9cb5ed1650cd74fb34929434e2210dd6b8728ffdc74d2ba6cbfc4d8172bb5f9a",
    "stepsScript.sml": "e70ea2568d81044013ff6f98a26e801ab896df5fe30d205f8d66122f800185fd",
    "Steps.thy": "ca2f018dce1fe18a8ee768042b76665711560367d3811f4f5ef7b74a7e14211b",
}


def replay(work, remote):
    src = fetch(work, remote)
    run("make", "bin/lem", cwd=src)
    run("lake", "build", "--wfail", "+" + MODULE)
    driver = f"import {MODULE}\nimport Lean.Data.Json\n#eval IO.println (Lean.toJson {MODULE}.fixtures).compress\n"
    groups = json.loads(run("lake", "env", "lean", "--stdin", input=driver, text=True))
    if [[name for name, _ in group] for group in groups] != [
        ["parity.lem", "client.lem"], ["mixed.lem"], ["steps.lem"]
    ]:
        raise ValueError("unexpected source groups")
    for group in groups:
        for name, text in group:
            (work / name).write_bytes(text.encode())
        for target in ["-hol", "-isa"]:
            run(src / "bin/lem", "-lib", src / "library", "-wl", "ign", target,
                *(name for name, _ in group), cwd=work)
    for name, expected in EXPECTED.items():
        actual = sha256((work / name).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"{name} differs at Lem {REV}, got {actual}")
    return dict(lem=REV, sha256=EXPECTED)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", nargs="?", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = replay(Path(directory), str(args.repository.resolve()) if args.repository else URL)
    print(json.dumps(result, indent=2))
