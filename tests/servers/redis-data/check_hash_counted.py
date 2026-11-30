#!/usr/bin/env python3
"""Compare the decoded counted hash forms with pinned standalone Redis."""

import json
import os
import subprocess
import tomllib

from check import C1, ROOT, TEST
from check_hash import check_model, running_redis
from check_sets import SetClient


def main():
    ledger = tomllib.loads((C1 / "data-bindings-hash-counted.toml").read_text())
    reference = json.loads((C1 / ledger["reference"]).read_text())
    result = subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
         "--run", TEST / "HashCountedDifferential.lean"],
        stdout=subprocess.PIPE, text=True, cwd=ROOT,
    )
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    cases = [json.loads(line) for line in result.stdout.splitlines()]
    forms = {form["id"]: form["inventory_entry"] for form in ledger["forms"]}
    observed = {case["form"]: bytes(case["argv"][0]).decode().lower()
                for case in cases if case["form"] is not None}
    assert observed == forms, (observed, forms)

    profiles = [
        ("listpack", (), {b"listpack"}),
        ("hashtable", ("--hash-max-listpack-entries", "0"), {b"hashtable"}),
        ("template", ("--hash-min-template-entries", "2", "--hash-max-template-entries", "128"),
         {b"listpack", b"template-listpack"}),
    ]
    for profile, config, encodings in profiles:
        with running_redis(reference, config) as path:
            check_model(cases, path, reference, encodings, client_type=SetClient)
        print(f"Redis {reference['release']} {profile}: matched {len(cases)} replies and logical stores")
    print(f"Exercised all {len(forms)} counted hash forms in the ledger")


if __name__ == "__main__":
    main()
