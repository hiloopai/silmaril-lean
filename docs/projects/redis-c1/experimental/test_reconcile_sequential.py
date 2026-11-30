import copy
import unittest

from reconcile_sequential import C1, FOUNDATION, QUEUE, SCOPE, reconcile


LISTS = f"{C1}/data-bindings-lists.toml"
DEFS = "Silmaril/Servers/Redis/Data/Defs.lean"
CHECKS = "Silmaril/Servers/Redis/Data/Checks.lean"
FIXTURE = "tests/servers/redis-data/Differential.lean"
RUNNER = "tests/servers/redis-data/check.py"


def core(name, family):
    return {
        "name": name, "family": family, "profiles": [SCOPE, "standalone-bundled"], "arity": -2,
        "source": f"src/commands/{name.replace('|', '-')}.json",
    }


class FixtureSnapshot:
    commit = "fixture"

    def __init__(self):
        rows = [core(name, "list") for name in ("lpop", "blpop")]
        rows += [core(name, "hash") for name in ("himport", "himport|set", "hrandfield")]
        rows += [core("unallocated", "misc"), dict(core("internal", "list"), profiles=[])]
        pins = {"server_commit": "redis-server", "runtime_image": "redis-image"}
        section = {"area": "collections", "selectors": ["@list", "himport|*", "hrandfield"],
                   "requires": [], "server": ["src/t_list.c"]}
        self.files = {
            QUEUE: {
                "schema": 1, "status": "experimental", "implementation_status": "planned",
                "audit_status": "targeted", "release": "8.12.0", "scope": SCOPE,
                "inventory": "../inventory.json", "reference": "../reference.json", "coverage": "../coverage.toml",
                "probes": "sequential-probes.json", "interfaces": {}, "choice": [],
                "initial_profile": "No deadlines and sequential handler steps.",
                "batch": [dict(section, id="data", stage="data")],
                "boundary": [dict(section, id="blocking", selectors=["blpop"])],
            },
            f"{C1}/inventory.json": dict(pins, schema=1, release="8.12.0", commands=rows),
            f"{C1}/reference.json": {
                "release": "8.12.0", "server": {"commit": pins["server_commit"]},
                "documentation": {"commit": "redis-docs"}, "runtime": {"image": pins["runtime_image"]},
            },
            f"{C1}/coverage.toml": {"schema": 1, "area": {"collections": {}}},
            f"{C1}/experimental/sequential-probes.json": {
                "schema": 1, "status": "targeted-observations", "profile": "standalone-bundled",
                "protocol": 3, "registry_flags": {},
                "cases": [{"id": "blocking-error", "rows": ["blpop"], "server": ["src/t_list.c"],
                           "connections": [[{"argv": ["BLPOP", "key", "bad"],
                                             "expected": {"error_prefix": "ERR"}}]]}],
            },
            FOUNDATION: {
                "schema": 1, "status": "experimental", "upstream_refinement": "unproved",
                "reference": "reference.json", "inventory": "inventory.json",
                "profile": {"inventory_profile": SCOPE, "release": "8.12.0", "mode": "standalone-primary"},
                "model": {"defs": DEFS, "kernel_examples": CHECKS},
                "empirical": {"kind": "sample differential check", "runtime_pin": "reference.json#runtime.image",
                              "fixture": FIXTURE, "runner": RUNNER},
                "forms": [{"inventory_entry": "lpop", "form": "LPOP key", "constructor": "lpop",
                           "coverage": "partial", "empirical_cases": ["existing list"],
                           "excluded_forms": ["LPOP key count"]}],
                "deferred": [
                    {"inventory_entry": "blpop", "form": "BLPOP key timeout"},
                    {"inventory_entries": ["himport", "himport|set"],
                     "forms": ["HIMPORT SET key fieldset value"], "boundary": "Requires a session."},
                ],
            },
            DEFS: "inductive Command where\n  | lpop (key : Key)\n  | hrandfieldCount (key : Key)\n",
            CHECKS: "", FIXTURE: "", RUNNER: "",
        }

    @property
    def paths(self):
        return self.files.keys()

    def read(self, path):
        return self.files[path]

    def load(self, path):
        return copy.deepcopy(self.read(path))

    def add_form(self, **changes):
        shard = self.load(FOUNDATION)
        shard.pop("deferred")
        shard["forms"] = [dict(shard["forms"][0], excluded_forms=[], empirical_cases=[], **changes)]
        self.files[LISTS] = shard


class ReconcileTest(unittest.TestCase):
    def setUp(self):
        self.snapshot = FixtureSnapshot()

    def test_absent_future_shards_and_no_root_credit(self):
        result = reconcile(self.snapshot)
        self.assertEqual(list(result["shards"]), [FOUNDATION])
        self.assertEqual(result["snapshot_commit"], "fixture")
        self.assertEqual(result["counts"]["modeled_form_records"], 1)
        self.assertEqual(result["counts"]["visible_inventory_entries_without_model_link"], 5)
        self.assertEqual(result["counts"]["source_only_inventory_entries"], 1)
        entries = result["entries"]
        lpop = entries["lpop"]["modeled_forms"][0]
        self.assertEqual(lpop["excluded_forms"], [{"text": "LPOP key count"}])
        self.assertEqual(lpop["checked_lean_model"]["kernel_examples"], CHECKS)
        self.assertEqual(lpop["sampled_differential"]["status"], "form_samples_declared")
        self.assertEqual(lpop["upstream_refinement"], "unproved")
        self.assertFalse(result["validation"]["lean_executed"])
        self.assertEqual(entries["blpop"]["open_boundaries"], ["blocking"])
        self.assertEqual(entries["blpop"]["targeted_probe_cases"], ["blocking-error"])
        self.assertEqual(entries["blpop"]["modeled_forms"], [])
        self.assertEqual(entries["blpop"]["excluded_or_open"][0]["status"], "open")
        self.assertIsNone(entries["unallocated"]["planned_batch"])
        self.assertIsNone(entries["himport"]["excluded_or_open"][0]["form"])
        self.assertEqual(entries["himport|set"]["excluded_or_open"][0]["form"], "HIMPORT SET key fieldset value")

    def test_separate_variant_links_existing_exclusion(self):
        self.snapshot.add_form(form="LPOP key count")
        entries = reconcile(self.snapshot)["entries"]
        singular, counted = sorted(entries["lpop"]["modeled_forms"], key=lambda row: row["form"])
        self.assertEqual(singular["excluded_forms"][0]["also_modeled_at"], f"{LISTS}:forms[1]")
        self.assertEqual(counted["sampled_differential"]["status"], "shard_fixture_only")

    def test_two_forms_can_share_constructor(self):
        self.snapshot.add_form(inventory_entry="hrandfield", form="HRANDFIELD key count",
                               argc=3, constructor="hrandfieldCount")
        shard = self.snapshot.files[LISTS]
        shard["forms"].append(dict(shard["forms"][0], form="HRANDFIELD key count WITHVALUES", argc=4))
        forms = reconcile(self.snapshot)["entries"]["hrandfield"]["modeled_forms"]
        self.assertEqual([form["argc"] for form in forms], [3, 4])

    def test_duplicate_exact_form_across_shards(self):
        self.snapshot.add_form(form="lpop   key")
        with self.assertRaisesRegex(ValueError, "duplicate exact form"):
            reconcile(self.snapshot)

    def test_model_evidence_can_stand_without_differential_evidence(self):
        shard = self.snapshot.files[FOUNDATION]
        del shard["empirical"]
        with self.assertRaisesRegex(ValueError, "sample cases without a shard fixture"):
            reconcile(self.snapshot)
        del shard["forms"][0]["empirical_cases"]
        result = reconcile(self.snapshot)
        self.assertEqual(result["counts"]["modeled_form_records"], 1)
        self.assertEqual(result["counts"]["form_records_without_differential_declaration"], 1)

    def test_dangling_inventory_and_constructor(self):
        form = self.snapshot.files[FOUNDATION]["forms"][0]
        for updates, message in (
            ({"inventory_entry": "lpop-typo"}, "unknown or out-of-profile inventory entry"),
            ({"constructor": "lpopTypo"}, "unknown Lean Command constructor"),
            ({"form": "RPOP key"}, "form names a different inventory entry"),
            ({"inventory_entry": "himport", "form": "HIMPORT SET key fieldset value"},
             "form names a registered subcommand"),
            ({"argc": 1}, "conflicts with inventory arity"),
            ({"redis_source": ["src/t_list.c"]}, "omits pinned registry path"),
        ):
            with self.subTest(updates=updates):
                form_original = form.copy()
                form.update(updates)
                with self.assertRaisesRegex(ValueError, message):
                    reconcile(self.snapshot)
                form.clear()
                form.update(form_original)

    def test_dangling_model_or_differential_file(self):
        for path in (CHECKS, FIXTURE, RUNNER):
            with self.subTest(path=path):
                contents = self.snapshot.files.pop(path)
                with self.assertRaisesRegex(ValueError, "invalid or missing repository"):
                    reconcile(self.snapshot)
                self.snapshot.files[path] = contents

    def test_present_unsupported_shard_fails(self):
        for path in (f"{C1}/new-family-bindings.toml", f"{C1}/data-bindings-new.toml"):
            with self.subTest(path=path):
                self.snapshot.files[path] = {"schema": 2}
                with self.assertRaisesRegex(ValueError, f"{path}: unsupported schema version"):
                    reconcile(self.snapshot)
                self.snapshot.files.pop(path)
        self.snapshot.files[LISTS] = dict(self.snapshot.files[FOUNDATION], new_form_records=[])
        with self.assertRaisesRegex(ValueError, "unsupported schema.*new_form_records"):
            reconcile(self.snapshot)

    def test_queue_and_empirical_links_cannot_drift(self):
        shard = self.snapshot.files[FOUNDATION]
        shard["queue_batch"] = "typo"
        with self.assertRaisesRegex(ValueError, "invalid queue batch"):
            reconcile(self.snapshot)
        del shard["queue_batch"]
        shard["empirical"]["runtime_pin"] = "reference.json#server"
        with self.assertRaisesRegex(ValueError, "invalid empirical runtime pin"):
            reconcile(self.snapshot)


if __name__ == "__main__":
    unittest.main()
