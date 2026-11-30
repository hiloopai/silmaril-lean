#!/usr/bin/env python3
"""Compare decoded LCS forms and logical stores with the pinned Redis C1 image."""

import json
import tomllib

from check import C1, check_redis, lean_cases


def option_tokens(argv):
    options = [bytes(arg).decode("ascii") for arg in argv[3:]]
    if "MINMATCHLEN" in options:
        options[options.index("MINMATCHLEN") + 1] = "min"
    return tuple(options)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    ledger = tomllib.loads((C1 / "data-bindings-lcs.toml").read_text())
    inventory = json.loads((C1 / ledger["inventory"]).read_text())
    assert ledger["profile"]["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    cases = lean_cases("LcsDifferential.lean")
    options = {option_tokens(case["argv"]) for case in cases if bytes(case["argv"][0]) == b"LCS"}
    declared = {tuple(form["form"].split()[3:]) for form in ledger["forms"]}
    assert options == declared, (options, declared)
    check_redis(cases, reference)
    print(f"Exercised {len(declared)} decoded LCS forms")


if __name__ == "__main__":
    main()
