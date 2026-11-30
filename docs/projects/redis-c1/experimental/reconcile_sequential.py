#!/usr/bin/env python3
"""Reconcile Redis 8.12.0 sequential evidence at a Git commit and emit JSON."""

import argparse
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tomllib

from check_sequential import require, select, validate


ROOT = Path(__file__).resolve().parents[4]
C1 = "docs/projects/redis-c1"
RELEASE = "8.12.0"
SCOPE = "standalone-core"
QUEUE = f"{C1}/experimental/sequential-queue.toml"
FOUNDATION = f"{C1}/data-bindings.toml"
GAP_SECTIONS = {"deferred": "open", "remaining": "open", "gaps": "open", "excluded": "excluded"}
SHARD_KEYS = set("""
    schema reference inventory coverage_ledger batch status upstream_refinement requires foundation
    profile coverage model empirical forms deferred remaining gaps excluded abstraction related
    integration refinement_obligations follow_on_interfaces sources source
    source_sha256 docs_sha256 pin queue sequential_queue queue_batch area family excluded_forms
""".split())
FORM_KEYS = set("""
    id inventory_entry form constructor coverage area alias_of argc redis_source docs empirical_cases
    cases excluded_forms semantics external_effects
""".split())
GAP_KEYS = set("""
    inventory_entry inventory_entries entries form forms boundary owner obligation obligations
    reason redis_source
""".split())


class Snapshot:
    def __init__(self, ref):
        self.commit = self.git("rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}").strip()
        self.paths = set(self.git("ls-tree", "-r", "--name-only", "-z", self.commit).split("\0"))
        self.contents = {}

    @staticmethod
    def git(*args):
        result = subprocess.run(["git", "-C", ROOT, *args], check=False, capture_output=True, text=True)
        require(result.returncode == 0, result.stderr.strip())
        return result.stdout

    def read(self, path):
        require(path in self.paths, f"missing repository path: {path}")
        if path not in self.contents:
            self.contents[path] = self.git("show", f"{self.commit}:{path}")
        return self.contents[path]

    def load(self, path):
        read = self.read(path)
        return json.loads(read) if path.endswith(".json") else tomllib.loads(read)


def repository_path(snapshot, value, suffix):
    require(isinstance(value, str) and value.endswith(suffix) and value in snapshot.paths,
            f"invalid or missing repository {suffix} path: {value!r}")
    return value


def ledger_path(shard, value):
    return str(PurePosixPath(shard).parent / value)


def schema_keys(record, known, label):
    require(isinstance(record, dict), f"unsupported schema for {label}: expected a table")
    extra = record.keys() - known
    require(not extra, f"unsupported schema for {label}: unknown fields {sorted(extra)}")


def records(value, label):
    require(isinstance(value, list), f"unsupported schema for {label}: expected an array of tables")
    return enumerate(value, 1)


def strings(value, label):
    require(isinstance(value, list) and all(isinstance(x, str) and x.strip() for x in value),
            f"unsupported schema for {label}: expected an array of nonempty strings")
    return value


def form_tokens(text):
    require(isinstance(text, str) and text.strip(), "expected a nonempty textual form")
    return text.split()


def normalized_form(name, text):
    tokens = form_tokens(text)
    command = name.split("|")
    require([token.lower() for token in tokens[:len(command)]] == command,
            f"{name}: form names a different inventory entry: {text!r}")
    # Registry words are case-insensitive. Keep the rest of the declared syntax literal.
    return " ".join([*command, *tokens[len(command):]])


def form_inventory_name(text, entries):
    parts = [part.lower() for part in form_tokens(text)]
    for size in range(len(parts), 0, -1):
        name = "|".join(parts[:size])
        if name in entries:
            return name
    raise ValueError(f"no referenced inventory entry for {text!r}")


def constructors(text):
    # The binding shards use one conventional inductive Command block.
    block = re.search(r"^inductive Command where\s*\n((?:[ \t]+[^\n]*\n)*)", text, re.MULTILINE)
    return set(re.findall(r"^\s*\|\s+([\w']+)\b", block[1], re.MULTILINE)) if block else set()


def known_entry(name, entries):
    require(isinstance(name, str) and name in entries, f"unknown or out-of-profile inventory entry: {name!r}")
    return entries[name]["inventory"]


def gap_rows(section, row, entries):
    schema_keys(row, GAP_KEYS, section)
    names = [key for key in ("inventory_entry", "inventory_entries", "entries") if key in row]
    require(len(names) == 1, f"unsupported schema for {section}: expected one inventory reference field")
    field = names[0]
    names = [row[field]] if field == "inventory_entry" else strings(row[field], field)
    require(names and len(names) == len(set(names)), f"{section}: empty or duplicate inventory references")
    for name in names:
        known_entry(name, entries)
    if "form" in row:
        require(len(names) == 1 and "forms" not in row, f"{section}: ambiguous form")
        normalized_form(names[0], row["form"])
        yield names[0], row["form"]
        return

    forms = row.get("forms", [])
    if isinstance(forms, str):
        forms = []  # Entry-level prose is retained with the original record.
    by_entry = {name: [] for name in names}
    for text in strings(forms, "forms"):
        by_entry[form_inventory_name(text, by_entry)].append(text)
    for name, matched in by_entry.items():
        for text in matched or [None]:
            yield name, text


def check_registry_source(form, row):
    if "redis_source" in form and row.get("source"):
        require(row["source"] in strings(form["redis_source"], "redis_source"),
                f'{row["name"]}: redis_source omits pinned registry path {row["source"]}')


def reconcile_shard(snapshot, path, inputs, entries, batches, areas, seen, reference):
    shard = snapshot.load(path)
    check_schema_version(shard, "binding shard")
    schema_keys(shard, SHARD_KEYS, "binding shard")
    required = {"reference", "inventory", "status", "upstream_refinement", "profile", "model", "forms"}
    missing = required - shard.keys()
    require(not missing, f"unsupported binding schema: missing fields {sorted(missing)}")
    require(shard["status"] == "experimental" and shard["upstream_refinement"] == "unproved",
            "unsupported evidence status or upstream refinement")
    profile = shard["profile"]
    require(profile["release"] == RELEASE and profile["inventory_profile"] == SCOPE,
            "binding profile differs from pinned inventory")
    batch_names = set()
    if "queue_batch" in shard:
        batch_names.add(shard["queue_batch"])
    for kind in ("reference", "inventory", "coverage_ledger", "queue", "sequential_queue"):
        if kind not in shard:
            continue
        filename, separator, fragment = shard[kind].partition("#")
        target = "queue" if kind == "sequential_queue" else kind
        require(ledger_path(path, filename) == inputs[target], f"{kind}: unexpected ledger path {filename}")
        if separator:
            require(target == "queue" and fragment, f"{kind}: unexpected fragment {fragment!r}")
            batch_names.add(fragment)
    require(len(batch_names) <= 1 and batch_names <= batches.keys(), f"invalid queue batch: {sorted(batch_names)}")
    batch = next(iter(batch_names), None)
    dependencies = strings(shard.get("requires", []), "requires")
    if "foundation" in shard:
        dependencies = [shard["foundation"], *dependencies]
    for target in dependencies:
        repository_path(snapshot, ledger_path(path, target), ".toml")
    inherited_profile = {}
    if "inherits" in profile:
        filename, _, section = profile["inherits"].partition("#")
        inherited = snapshot.load(ledger_path(path, filename))
        require(section == "profile" and section in inherited, f'unknown profile: {profile["inherits"]}')
        inherited_profile = inherited[section]
    require(profile.get("mode", inherited_profile.get("mode")) == "standalone-primary",
            "unsupported model mode: expected standalone-primary")
    for actual, expected, label in (
        (shard.get("pin", {}).get("server_commit", reference["server"]["commit"]),
         reference["server"]["commit"], "pin.server_commit"),
        (profile.get("server_commit", reference["server"]["commit"]), reference["server"]["commit"],
         "profile.server_commit"),
        (shard.get("pin", {}).get("docs_commit", reference["documentation"]["commit"]),
         reference["documentation"]["commit"], "pin.docs_commit"),
    ):
        require(actual == expected, f"{label}: differs from pinned reference")

    model = shard["model"]
    defs = repository_path(snapshot, model["defs"], ".lean")
    checks = repository_path(snapshot, model["kernel_examples"], ".lean")
    for key, value in model.items():
        if key in {"theorems", "value"} or (isinstance(value, str) and value.endswith(".lean")):
            repository_path(snapshot, value, ".lean")
    declared_constructors = constructors(snapshot.read(defs))
    differential = {"status": "no_differential_declared"}
    if "empirical" in shard:
        empirical = shard["empirical"]
        require(empirical["kind"] == "sample differential check", "unsupported empirical evidence kind")
        require(empirical["runtime_pin"] == shard["reference"] + "#runtime.image", "invalid empirical runtime pin")
        differential = {
            "status": "shard_fixture_only",
            "fixture": repository_path(snapshot, empirical["fixture"], ".lean"),
            "runner": repository_path(snapshot, empirical["runner"], ".py"),
        }

    forms = shard["forms"]
    require(forms, "empty form ledger")
    ids = set()
    for index, form in records(forms, "forms"):
        schema_keys(form, FORM_KEYS, f"forms[{index}]")
        name = form["inventory_entry"]
        row = known_entry(name, entries)
        require(SCOPE in row["profiles"], f"{name}: modeled form outside {SCOPE}")
        key = (name, normalized_form(name, form["form"]))
        require(form_inventory_name(form["form"], entries) == name,
                f'{name}: form names a registered subcommand: {form["form"]!r}')
        require(key not in seen, f'duplicate exact form {form["form"]!r}; first declared at {seen.get(key)}')
        seen[key] = f"{path}:forms[{index}]"
        if "id" in form:
            require(isinstance(form["id"], str) and form["id"] and form["id"] not in ids,
                    f'duplicate or invalid form ID: {form["id"]!r}')
            ids.add(form["id"])
        if batch is not None:
            require(entries[name]["planned_batch"] == batch, f"{name}: outside queue batch {batch}")
        if "area" in form:
            require(form["area"] in areas, f'{name}: unknown coverage area {form["area"]}')
        if "alias_of" in form:
            form_inventory_name(form["alias_of"], entries)
        if "argc" in form:
            arity = row["arity"]
            argc = form["argc"]
            require(type(argc) is int and (argc == arity if arity > 0 else argc >= -arity),
                    f"{name}: argc {argc} conflicts with inventory arity {arity}")
        check_registry_source(form, row)
        require(form.get("coverage") in {None, "full", "partial", "relational"},
                f'{name}: unsupported form coverage {form.get("coverage")!r}')
        exclusions = strings(form.get("excluded_forms", []), "excluded_forms")
        constructor = form.get("constructor")
        if constructor is not None:
            require(constructor in declared_constructors, f"{name}: unknown Lean Command constructor {constructor!r}")
        require(not ({"cases", "empirical_cases"} <= form.keys()), f"{name}: ambiguous sample declarations")
        samples = strings(form.get("empirical_cases", form.get("cases", [])), "sample cases")
        require(not samples or "empirical" in shard, f"{name}: sample cases without a shard fixture")
        sampled = dict(differential, cases=samples)
        if samples:
            sampled["status"] = "form_samples_declared"
        entries[name]["modeled_forms"].append({
            **form,
            "shard": path,
            "shard_form_index": index,
            "checked_lean_model": {
                "status": "kernel_check_linked", "defs": defs, "kernel_examples": checks,
                "constructor": constructor,
            },
            "sampled_differential": sampled,
            "upstream_refinement": shard["upstream_refinement"],
            "excluded_forms": [{"text": text} for text in exclusions],
        })

    for section, status in GAP_SECTIONS.items():
        for index, gap in records(shard.get(section, []), section):
            for name, form in gap_rows(section, gap, entries):
                check_registry_source(gap, entries[name]["inventory"])
                entries[name]["excluded_or_open"].append({
                    "status": status, "form": form, "shard": path, "section": section, "index": index,
                    "declaration": gap,
                })
    shard_context = {key: value for key, value in shard.items() if key not in {"forms", *GAP_SECTIONS}}
    # Some shards have prose exclusions keyed by entry, plus an unallocated remainder.
    for name, exclusions in shard.get("excluded_forms", {}).items():
        if name != "other":
            known_entry(name, entries)
            for text in strings(exclusions, f"excluded_forms.{name}"):
                entries[name]["excluded_or_open"].append({
                    "status": "excluded", "form": None, "shard": path, "section": "excluded_forms",
                    "declaration": text,
                })
    return shard_context


def check_schema_version(ledger, label):
    require(isinstance(ledger, dict), f"unsupported schema for {label}: expected an object")
    version = ledger.get("schema")
    require(type(version) is int and version == 1, f"unsupported schema version for {label}: {version!r}")


def reconcile(snapshot):
    queue = snapshot.load(QUEUE)
    check_schema_version(queue, QUEUE)
    # Current inputs are sibling ledgers and the local targeted probe file.
    inputs = {
        "queue": QUEUE,
        "inventory": f"{C1}/inventory.json",
        "reference": f"{C1}/reference.json",
        "coverage_ledger": f"{C1}/coverage.toml",
        "probes": f"{C1}/experimental/sequential-probes.json",
    }
    for key, expected in (("inventory", "../inventory.json"), ("reference", "../reference.json"),
                          ("coverage", "../coverage.toml"), ("probes", "sequential-probes.json")):
        require(queue[key] == expected, f"unsupported queue {key} path: {queue[key]}")
    inventory, reference, coverage, probes = (
        snapshot.load(inputs[key]) for key in ("inventory", "reference", "coverage_ledger", "probes")
    )
    for kind, ledger in (("inventory", inventory), ("coverage_ledger", coverage), ("probes", probes)):
        check_schema_version(ledger, inputs[kind])
    validate(queue, inventory, reference, coverage, probes,
             argparse.Namespace(redis_source=None, redis_docs=None))
    require(queue["release"] == RELEASE, f"this reconciliation targets pinned Redis {RELEASE}")
    rows = {row["name"]: row for row in inventory["commands"]}
    entries = {
        name: {"inventory": row, "planned_batch": None, "open_boundaries": [],
               "modeled_forms": [], "excluded_or_open": [], "targeted_probe_cases": []}
        for name, row in rows.items() if SCOPE in row["profiles"] or not row["profiles"]
    }
    batches = {batch["id"]: batch for batch in queue["batch"]}
    boundaries = {boundary["id"]: boundary for boundary in queue["boundary"]}
    for key, batch in batches.items():
        for name in select(batch["selectors"], rows):
            entries[name]["planned_batch"] = key
    for key, boundary in boundaries.items():
        for name in select(boundary["selectors"], rows) & entries.keys():
            entries[name]["open_boundaries"].append(key)
    for case in probes["cases"]:
        for name in set(case["rows"]) & entries.keys():
            entries[name]["targeted_probe_cases"].append(case["id"])

    paths = sorted(p for p in snapshot.paths if p.startswith(f"{C1}/") and p.endswith(".toml")
                   and "-bindings" in PurePosixPath(p).name and PurePosixPath(p).parent == PurePosixPath(C1))
    require(FOUNDATION in paths, f"missing required foundation shard: {FOUNDATION}")
    seen, shards = {}, {}
    for path in paths:
        try:
            shards[path] = reconcile_shard(snapshot, path, inputs, entries, batches, coverage["area"],
                                           seen, reference)
        except (LookupError, TypeError, AttributeError, ValueError) as error:
            raise ValueError(f"{path}: {error}") from error
    for name, entry in entries.items():
        for form in entry["modeled_forms"]:
            for excluded in form["excluded_forms"]:
                # Exclusions can be prose. Match only a literal form at the same registry entry.
                try:
                    key = (name, normalized_form(name, excluded["text"]))
                except ValueError:
                    continue
                if key in seen:
                    excluded["also_modeled_at"] = seen[key]

    visible = [entry for entry in entries.values() if SCOPE in entry["inventory"]["profiles"]]
    form_rows = [form for entry in visible for form in entry["modeled_forms"]]
    counts = {
        "visible_inventory_entries": len(visible),
        "visible_inventory_entries_queued": sum(bool(entry["planned_batch"]) for entry in visible),
        "visible_inventory_entries_unqueued": sum(entry["planned_batch"] is None for entry in visible),
        "visible_inventory_entries_with_model_link": sum(bool(entry["modeled_forms"]) for entry in visible),
        "visible_inventory_entries_without_model_link": sum(not entry["modeled_forms"] for entry in visible),
        "queued_visible_inventory_entries_without_model_link": sum(
            bool(entry["planned_batch"]) and not entry["modeled_forms"] for entry in visible),
        "source_only_inventory_entries": len(entries) - len(visible),
        "planned_batches": len(batches),
        "open_queue_boundaries": len(boundaries),
        "modeled_form_records": len(form_rows),
        "form_records_with_declared_samples": sum(
            form["sampled_differential"]["status"] == "form_samples_declared" for form in form_rows),
        "form_records_with_shard_fixture_only": sum(
            form["sampled_differential"]["status"] == "shard_fixture_only" for form in form_rows),
        "form_records_without_differential_declaration": sum(
            form["sampled_differential"]["status"] == "no_differential_declared" for form in form_rows),
        "form_records_with_unproved_upstream_refinement": sum(
            form["upstream_refinement"] == "unproved" for form in form_rows),
        "form_records_with_local_exclusions": sum(bool(form["excluded_forms"]) for form in form_rows),
        "inventory_entries_with_explicit_gap_records": sum(
            bool(entry["excluded_or_open"]) for entry in entries.values()),
        "targeted_upstream_probe_cases": len(probes["cases"]),
    }
    return {
        "schema": 1, "snapshot_commit": snapshot.commit, "release": queue["release"],
        "inventory_profile": SCOPE, "initial_profile": queue["initial_profile"], "inputs": inputs,
        "pins": {"server_commit": inventory["server_commit"], "runtime_image": inventory["runtime_image"],
                 "docs_commit": reference["documentation"]["commit"]},
        "validation": {"mode": "static_link_check", "lean_executed": False, "differential_executed": False,
                       "upstream_probes_executed": False},
        "counts": counts, "shards": shards, "planned_batches": batches,
        "open_queue_boundaries": boundaries, "interfaces": queue["interfaces"], "entries": entries,
        "choice_obligations": queue["choice"],
        "targeted_upstream_probes": probes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="origin/main", help="local Git ref or commit to read (default: origin/main)")
    args = parser.parse_args()
    try:
        report = reconcile(Snapshot(args.ref))
    except (OSError, LookupError, TypeError, ValueError) as error:
        parser.exit(1, f"Redis evidence reconciliation failed: {error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
