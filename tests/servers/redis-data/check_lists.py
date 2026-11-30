#!/usr/bin/env python3
"""Check the list bindings and compare the mixed Lean schedule with pinned Redis."""

import json
import tomllib

from check import C1, ROOT, check_redis, lean_cases


def check_list_bindings(cases, reference):
    bindings = tomllib.loads((C1 / "data-bindings-lists.toml").read_text())
    foundation = tomllib.loads((C1 / bindings["foundation"]).read_text())
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    profile = bindings["profile"]["inventory_profile"]
    rows = {row["name"]: row for row in inventory["commands"]
            if row["family"] == "list" and profile in row["profiles"]}
    blocking = {name for name, row in rows.items() if "blocking" in row["flags"]}
    inherited = {form["inventory_entry"] for form in foundation["forms"]}
    covered = {form["inventory_entry"] for form in bindings["forms"]}
    deferred = {form["inventory_entry"] for form in bindings["deferred"]}

    assert bindings["profile"]["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    assert len(covered) == len(bindings["forms"])
    assert len(deferred) == len(bindings["deferred"])
    assert deferred == blocking
    assert covered | (inherited & rows.keys()) == rows.keys() - blocking
    assert covered & inherited == {"lpop"}
    assert {bytes(case["argv"][0]).decode().lower() for case in cases} == covered | {"set", "lpush"}
    assert {len(case["argv"]) for case in cases if bytes(case["argv"][0]) == b"LPOP"} == {2, 3}
    assert {len(case["argv"]) for case in cases if bytes(case["argv"][0]) == b"RPOP"} == {2, 3}

    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    for form in bindings["forms"]:
        name = form["inventory_entry"]
        assert rows[name]["source"] in form["redis_source"]
        assert form["form"].split()[0].lower() == name
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in source)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")
    for form in bindings["deferred"]:
        assert form["form"].split()[0].lower() == form["inventory_entry"]
    return bindings["empirical"]["list_max_listpack_size"]


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    cases = lean_cases("ListsDifferential.lean")
    for limit in check_list_bindings(cases, reference):
        print(f"list-max-listpack-size {limit}", flush=True)
        check_redis(cases, reference, "--list-max-listpack-size", str(limit))


if __name__ == "__main__":
    main()
