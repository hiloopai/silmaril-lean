"""Unittest suite for the external BDASL BLAKE3 authenticator.

Discovered automatically by `.github/workflows/ci-helpers.yml`
(`python3 -m unittest discover -s scripts -p 'test_*.py'`).
"""

from __future__ import annotations

import hashlib
import importlib.util
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CHECKER_PATH = REPO_ROOT / "scripts" / "check-dasl-function-bag.py"

_spec = importlib.util.spec_from_file_location("check_dasl_function_bag", CHECKER_PATH)
assert _spec is not None and _spec.loader is not None
checker = importlib.util.module_from_spec(_spec)
import sys
sys.modules[_spec.name] = checker
_spec.loader.exec_module(checker)


class TestDaslFunctionBagBdaslAuth(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        checker.blake3_ref.selftest()
        cls.fixture = checker.load_fixture_from_lean()
        cls.og_root, cls.og_wire = cls.fixture["ogLeafPairBag"]
        cls.g4_cid, cls.g4_wire = cls.fixture["get4"]
        cls.ts_cid, cls.ts_wire = cls.fixture["threadsafe"]
        cls.og_store = {
            cls.og_root.cid_bytes: cls.og_wire,
            cls.g4_cid.cid_bytes: cls.g4_wire,
            cls.ts_cid.cid_bytes: cls.ts_wire,
        }
        cls.jd_root, cls.jd_wire = cls.fixture["julianDayCallBag"]
        cls.vj_cid, cls.vj_wire = cls.fixture["validJulianDay"]
        cls.cy_cid, cls.cy_wire = cls.fixture["computeYMD"]
        cls.jd_store = {
            cls.jd_root.cid_bytes: cls.jd_wire,
            cls.vj_cid.cid_bytes: cls.vj_wire,
            cls.cy_cid.cid_bytes: cls.cy_wire,
        }

    def assertFailsKind(self, expected_kind: str, fn) -> None:
        with self.assertRaises(checker.BdaslError) as ctx:
            fn()
        self.assertEqual(ctx.exception.kind, expected_kind)

    def test_positive_og_leaf_pair_strict(self) -> None:
        res = checker.authenticate_bag(self.og_root, self.og_store, allow_opaque=False)
        self.assertEqual(res["bag_name"], "sqlite-3541-og-leaf-pair")
        self.assertEqual(set(res["members"].keys()), {(0, 1294), (0, 2854)})

    def test_positive_julian_day_allow_opaque_and_strict_rejects(self) -> None:
        self.assertFailsKind(
            "opaque_rejected",
            lambda: checker.authenticate_bag(self.jd_root, self.jd_store, allow_opaque=False),
        )
        res = checker.authenticate_bag(self.jd_root, self.jd_store, allow_opaque=True)
        self.assertEqual(res["bag_name"], "sqlite-3541-julian-day-call-bag")
        self.assertEqual(set(res["members"].keys()), {(0, 25), (1, 1079)})

    def test_positive_raw_blob_residual_authenticated(self) -> None:
        raw_blob = b"\x90\x90\x90\x90"
        blob_cid = checker.blake3_raw_cid(raw_blob)
        decoded = checker.decode_drisl(self.og_wire)
        decoded[1][6] = [[0, "pad-0", ["some", blob_cid], "padding"]]
        new_root_wire = checker.encode_drisl(decoded)
        new_root = checker.blake3_object_cid(new_root_wire)
        store = dict(self.og_store)
        store[new_root.cid_bytes] = new_root_wire
        store[blob_cid.cid_bytes] = raw_blob
        res = checker.authenticate_bag(new_root, store, allow_opaque=False)
        self.assertEqual(res["blobs"], [blob_cid.base32()])

    def test_wrong_pinned_root_rejected(self) -> None:
        # Attacker substitutes a valid different bag under a different CID,
        # but caller pinned `self.og_root`:
        attacker_store = dict(self.jd_store)
        self.assertFailsKind(
            "missing_root",
            lambda: checker.authenticate_bag(self.og_root, attacker_store, allow_opaque=False),
        )
        # Attacker places `jd_wire` at `self.og_root`:
        swapped_root_store = dict(self.og_store)
        swapped_root_store[self.og_root.cid_bytes] = self.jd_wire
        self.assertFailsKind(
            "digest_mismatch",
            lambda: checker.authenticate_bag(self.og_root, swapped_root_store, allow_opaque=False),
        )

    def test_missing_member_rejected(self) -> None:
        incomplete = {
            self.og_root.cid_bytes: self.og_wire,
            self.ts_cid.cid_bytes: self.ts_wire,
        }
        self.assertFailsKind(
            "missing_member",
            lambda: checker.authenticate_bag(self.og_root, incomplete, allow_opaque=False),
        )

    def test_tampered_member_bytes_and_digest_rejected(self) -> None:
        tampered = dict(self.og_store)
        tampered[self.g4_cid.cid_bytes] = self.ts_wire
        self.assertFailsKind(
            "digest_mismatch",
            lambda: checker.authenticate_bag(self.og_root, tampered, allow_opaque=False),
        )
        flipped_wire = bytearray(self.ts_wire)
        flipped_wire[-1] ^= 0x01
        tampered2 = dict(self.og_store)
        tampered2[self.ts_cid.cid_bytes] = bytes(flipped_wire)
        self.assertFailsKind(
            "digest_mismatch",
            lambda: checker.authenticate_bag(self.og_root, tampered2, allow_opaque=False),
        )

    def test_wrong_hash_profile_sha256_rejected(self) -> None:
        sha256_cid = checker.CidLink(
            bytes([0x01, checker.CODEC_DRISL, checker.MH_SHA256, 32]) + hashlib.sha256(self.g4_wire).digest()
        )
        self.assertFailsKind(
            "wrong_hash_profile",
            lambda: checker.authenticate_bag(sha256_cid, {sha256_cid.cid_bytes: self.g4_wire}, allow_opaque=False),
        )

    def test_raw_as_object_and_object_as_raw_rejected(self) -> None:
        raw_root = checker.blake3_raw_cid(self.og_wire)
        self.assertFailsKind(
            "raw_as_object",
            lambda: checker.authenticate_bag(raw_root, {raw_root.cid_bytes: self.og_wire}, allow_opaque=False),
        )
        raw_member = checker.blake3_raw_cid(self.g4_wire)
        dec = checker.decode_drisl(self.og_wire)
        dec[1][2][0][2] = raw_member
        bad_bag_wire = checker.encode_drisl(dec)
        bad_root = checker.blake3_object_cid(bad_bag_wire)
        store = dict(self.og_store)
        store[bad_root.cid_bytes] = bad_bag_wire
        store[raw_member.cid_bytes] = self.g4_wire
        self.assertFailsKind(
            "raw_as_object",
            lambda: checker.authenticate_bag(bad_root, store, allow_opaque=False),
        )
        # Object CID referenced as residual raw blob:
        dec2 = checker.decode_drisl(self.og_wire)
        dec2[1][6] = [[0, "bad-blob", ["some", self.g4_cid], "wrong codec"]]
        bad_bag_wire2 = checker.encode_drisl(dec2)
        bad_root2 = checker.blake3_object_cid(bad_bag_wire2)
        store2 = dict(self.og_store)
        store2[bad_root2.cid_bytes] = bad_bag_wire2
        self.assertFailsKind(
            "object_as_raw",
            lambda: checker.authenticate_bag(bad_root2, store2, allow_opaque=False),
        )

    def test_noncanonical_and_malformed_cbor_rejected(self) -> None:
        self.assertFailsKind("noncanonical_cbor", lambda: checker.decode_drisl(self.ts_wire + b"\x00"))
        self.assertFailsKind("noncanonical_cbor", lambda: checker.decode_drisl(b"\x9f\xff"))
        self.assertFailsKind("noncanonical_cbor", lambda: checker.decode_drisl(b"\x18\x00"))

    def test_foreign_schema_payload_rejected(self) -> None:
        foreign_wire = checker.encode_drisl(["silmaril/call-graph/v1", [["0" * 64, "m/v1", "s/v1"], [], []]])
        foreign_cid = checker.blake3_object_cid(foreign_wire)
        dec = checker.decode_drisl(self.og_wire)
        dec[1][2][0][2] = foreign_cid
        bad_bag_wire = checker.encode_drisl(dec)
        bad_root = checker.blake3_object_cid(bad_bag_wire)
        store = dict(self.og_store)
        store[bad_root.cid_bytes] = bad_bag_wire
        store[foreign_cid.cid_bytes] = foreign_wire
        self.assertFailsKind(
            "foreign_schema",
            lambda: checker.authenticate_bag(bad_root, store, allow_opaque=False),
        )

    def test_stale_modified_handoff_detected(self) -> None:
        # Simulate flipping a single hex byte in BdaslFixture.lean's threadsafeDigest:
        original_text = checker.FIXTURE_LEAN.read_text(encoding="utf-8")
        mutated_text = original_text.replace("0x1f, 0x98,", "0x00, 0x98,", 1)
        self.assertNotEqual(original_text, mutated_text)
        mutated_fixture = checker.parse_fixture_lean(mutated_text)
        store = {
            mutated_fixture["ogLeafPairBag"][0].cid_bytes: mutated_fixture["ogLeafPairBag"][1],
            mutated_fixture["get4"][0].cid_bytes: mutated_fixture["get4"][1],
            mutated_fixture["threadsafe"][0].cid_bytes: mutated_fixture["threadsafe"][1],
        }
        # `ogLeafPairBag` references the original `threadsafe` CID, so the mutated
        # `threadsafe` entry either misses or mismatches BLAKE3!
        with self.assertRaises(checker.BdaslError) as ctx:
            checker.authenticate_bag(mutated_fixture["ogLeafPairBag"][0], store, allow_opaque=False)
        self.assertIn(ctx.exception.kind, ("missing_member", "digest_mismatch"))


if __name__ == "__main__":
    unittest.main()
