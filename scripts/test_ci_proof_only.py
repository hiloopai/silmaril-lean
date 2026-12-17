import runpy
import unittest
from pathlib import Path


proof_only = runpy.run_path(str(Path(__file__).with_name("ci-proof-only.py")))["proof_only"]


def edit(path, mode="100644 100644", status="M"):
    return f":{mode} abc123 def456 {status}\0{path}\0".encode()


class ProofOnlyTests(unittest.TestCase):
    module = edit("Silmaril/Proofs/SSA/LazyTarget/Construction.lean", "000000 100644", "A")
    companions = (edit("docs/ssa/ssa-v2/lazy-target.md") +
                  edit("tests/ssa/lazy-target/Replay.lean"))

    def test_proof_and_companions(self):
        self.assertTrue(proof_only(self.module + self.companions))
        self.assertTrue(proof_only(self.module + edit("docs/ssa/ssa-v2/delta-ro-tot-ra.tsv")))
        for topic in ["Dwarf", "Logic/Lem", "Semantics/PwT", "Formats/Parquet", "Formats/Feather"]:
            self.assertTrue(proof_only(edit(f"Silmaril/{topic}/Example/Thms.lean")))
        self.assertFalse(proof_only(self.companions))

    def test_one_other_input_requires_helpers(self):
        for path in ["tests/ssa/RVSDGTheta.lean", "tests/ssa/lazy-inv/check_source.py",
                     "Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean",
                     "corpus/receipt.json", "tools/check.lean", "scripts/test_ci_targets.py",
                     ".github/paths-filter.yml", "policy.toml", "lakefile.toml", "Makefile",
                     "docs/ssa/dwarf/name-index.py", "new/unknown.lean"]:
            with self.subTest(path=path):
                self.assertFalse(proof_only(self.module + edit(path)))

    def test_ambiguous_or_incomplete_diff(self):
        self.assertFalse(proof_only(b""))
        self.assertFalse(proof_only(self.module[:-1]))
        self.assertFalse(proof_only(self.module + b":100644 100644 abc def M\0"))
        for mode, status in [("100644 000000", "D"), ("100644 100755", "M"),
                             ("000000 120000", "A"), ("100644 100644", "R100")]:
            self.assertFalse(proof_only(self.module + edit("Silmaril/SSA/X.lean", mode, status)))
