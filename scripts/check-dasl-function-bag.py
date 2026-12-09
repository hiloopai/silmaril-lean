#!/usr/bin/env python3
"""External deterministic BDASL + BLAKE3 authenticator for Silmaril DASL
function bags (`silmaril/function-bag/v1`), per-function objects
(`silmaril/asm-function/v1`), and extensible basic IR (`silmaril/ir/v1`).

Uses the repository's real BLAKE3 reference implementation
(`scripts/blake3-layout/reference.py`, self-tested against official BLAKE3
vectors) and authenticates the single-source-of-truth fixture committed in
`Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean`:

1. Authenticates the caller-pinned root CID (`0x01 0x71 0x1e 0x20 || blake3(wire)`)
   so an attacker cannot substitute both root bytes and root name.
2. Authenticates every reachable member object block (`codec = 0x71`,
   `multihash = 0x1e` BLAKE3, 32 bytes) and any consumed residual raw blob
   (`codec = 0x55`, `multihash = 0x1e` BLAKE3, 32 bytes).
3. Enforces canonical DRISL CBOR parsing (shortest heads, definite lengths, no
   trailing bytes, sorted unique map keys) and byte-for-byte re-encoding.
4. Enforces schema, logical ID, ABI/type interface, and IR dialect policy.
5. Distinguishes malformed/noncanonical CBOR, wrong CID profile/multihash,
   raw-vs-object codec confusion, missing blocks, wrong pinned root, and
   BLAKE3 digest mismatch.

Note: BLAKE3 authentication is performed externally here (and in CI via
`scripts/test_dasl_function_bag.py`), not recomputed inside Lean. Exact-digest
verification is not a collision-resistance proof.
"""

from __future__ import annotations

import argparse
import base64
import dataclasses
import hashlib
import pathlib
import re
import subprocess
import sys
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
FIXTURE_LEAN = REPO_ROOT / "Silmaril" / "Elf" / "Corpus" / "SqliteDaslBag" / "BdaslFixture.lean"

sys.path.insert(0, str(REPO_ROOT / "scripts" / "blake3-layout"))
import reference as blake3_ref  # noqa: E402


CODEC_RAW = 0x55
CODEC_DRISL = 0x71
MH_SHA256 = 0x12
MH_BLAKE3 = 0x1E
DIGEST_LEN = 32


@dataclasses.dataclass(frozen=True)
class CidLink:
    cid_bytes: bytes

    @property
    def version(self) -> int:
        return self.cid_bytes[0]

    @property
    def codec(self) -> int:
        return self.cid_bytes[1]

    @property
    def mh_code(self) -> int:
        return self.cid_bytes[2]

    @property
    def digest(self) -> bytes:
        return self.cid_bytes[4:]

    def base32(self) -> str:
        return "b" + base64.b32encode(self.cid_bytes).decode("ascii").lower().rstrip("=")


class BdaslError(ValueError):
    def __init__(self, kind: str, message: str):
        super().__init__(f"{kind}: {message}")
        self.kind = kind


def blake3_digest(raw: bytes) -> bytes:
    return blake3_ref.Tree(raw).digest()


def blake3_cid(raw: bytes, codec: int) -> CidLink:
    if codec not in (CODEC_RAW, CODEC_DRISL):
        raise BdaslError("bad_codec", f"unsupported BDASL codec 0x{codec:02x}")
    return CidLink(bytes([0x01, codec, MH_BLAKE3, DIGEST_LEN]) + blake3_digest(raw))


def blake3_object_cid(raw: bytes) -> CidLink:
    return blake3_cid(raw, CODEC_DRISL)


def blake3_raw_cid(raw: bytes) -> CidLink:
    return blake3_cid(raw, CODEC_RAW)


def _encode_head(major: int, val: int) -> bytes:
    if val < 0:
        raise BdaslError("malformed_cbor", f"negative head argument {val}")
    prefix = major << 5
    if val < 24:
        return bytes([prefix | val])
    if val < 0x100:
        return bytes([prefix | 24, val])
    if val < 0x10000:
        return bytes([prefix | 25]) + val.to_bytes(2, "big")
    if val < 0x100000000:
        return bytes([prefix | 26]) + val.to_bytes(4, "big")
    if val < (1 << 64):
        return bytes([prefix | 27]) + val.to_bytes(8, "big")
    raise BdaslError("malformed_cbor", f"head argument out of range: {val}")


def _decode_head(buf: bytes, pos: int) -> tuple[int, int, int]:
    if pos >= len(buf):
        raise BdaslError("malformed_cbor", "unexpected EOF")
    b = buf[pos]
    major = b >> 5
    ai = b & 0x1F
    pos += 1
    if ai < 24:
        return major, ai, pos
    if ai == 24:
        if pos + 1 > len(buf):
            raise BdaslError("malformed_cbor", "truncated 1-byte arg")
        val = buf[pos]
        if val < 24:
            raise BdaslError("noncanonical_cbor", "non-minimal 1-byte arg")
        return major, val, pos + 1
    if ai == 25:
        if pos + 2 > len(buf):
            raise BdaslError("malformed_cbor", "truncated 2-byte arg")
        val = int.from_bytes(buf[pos : pos + 2], "big")
        if val < 0x100:
            raise BdaslError("noncanonical_cbor", "non-minimal 2-byte arg")
        return major, val, pos + 2
    if ai == 26:
        if pos + 4 > len(buf):
            raise BdaslError("malformed_cbor", "truncated 4-byte arg")
        val = int.from_bytes(buf[pos : pos + 4], "big")
        if val < 0x10000:
            raise BdaslError("noncanonical_cbor", "non-minimal 4-byte arg")
        return major, val, pos + 4
    if ai == 27:
        if pos + 8 > len(buf):
            raise BdaslError("malformed_cbor", "truncated 8-byte arg")
        val = int.from_bytes(buf[pos : pos + 8], "big")
        if val < 0x100000000:
            raise BdaslError("noncanonical_cbor", "non-minimal 8-byte arg")
        return major, val, pos + 8
    raise BdaslError("noncanonical_cbor", f"indefinite or reserved additional info {ai}")


def validate_bdasl_cid_bytes(cid: bytes, *, require_blake3: bool = True) -> CidLink:
    if len(cid) != 36:
        raise BdaslError("malformed_cid", f"expected 36-byte CIDv1, got {len(cid)}")
    if cid[0] != 0x01:
        raise BdaslError("malformed_cid", f"expected CIDv1 (0x01), got 0x{cid[0]:02x}")
    if cid[1] not in (CODEC_RAW, CODEC_DRISL):
        raise BdaslError("bad_codec", f"unsupported BDASL codec 0x{cid[1]:02x}")
    if require_blake3:
        if cid[2] != MH_BLAKE3:
            raise BdaslError("wrong_hash_profile", f"expected BLAKE3 (0x1e), got 0x{cid[2]:02x}")
    elif cid[2] not in (MH_SHA256, MH_BLAKE3):
        raise BdaslError("wrong_hash_profile", f"unsupported BDASL multihash 0x{cid[2]:02x}")
    if cid[3] != DIGEST_LEN:
        raise BdaslError("malformed_cid", f"expected 32-byte digest length, got {cid[3]}")
    return CidLink(cid)


def _validate_tag42_payload(payload: bytes, *, require_blake3: bool = True) -> CidLink:
    if len(payload) != 37 or payload[0] != 0x00:
        raise BdaslError("malformed_cid", "tag-42 payload must start with 0x00 followed by 36-byte CID")
    return validate_bdasl_cid_bytes(payload[1:], require_blake3=require_blake3)


def decode_drisl(buf: bytes, *, require_blake3: bool = True) -> Any:
    def _rec(pos: int) -> tuple[Any, int]:
        major, val, pos = _decode_head(buf, pos)
        if major == 0:
            if val >= (1 << 63):
                raise BdaslError("malformed_cbor", "signed i64 overflow")
            return val, pos
        if major == 1:
            n = -1 - val
            if n < -(1 << 63):
                raise BdaslError("malformed_cbor", "signed i64 underflow")
            return n, pos
        if major == 2:
            if pos + val > len(buf):
                raise BdaslError("malformed_cbor", "truncated byte string")
            return buf[pos : pos + val], pos + val
        if major == 3:
            if pos + val > len(buf):
                raise BdaslError("malformed_cbor", "truncated text string")
            raw = buf[pos : pos + val]
            try:
                return raw.decode("utf-8"), pos + val
            except UnicodeDecodeError as exc:
                raise BdaslError("malformed_cbor", "invalid UTF-8") from exc
        if major == 4:
            items = []
            for _ in range(val):
                item, pos = _rec(pos)
                items.append(item)
            return items, pos
        if major == 5:
            out = {}
            prev_key_enc = None
            for _ in range(val):
                k, pos = _rec(pos)
                if not isinstance(k, str):
                    raise BdaslError("malformed_cbor", "non-string map key")
                k_enc = encode_drisl(k)
                if prev_key_enc is not None and k_enc <= prev_key_enc:
                    raise BdaslError("noncanonical_cbor", "unsorted or duplicate map keys")
                prev_key_enc = k_enc
                v, pos = _rec(pos)
                out[k] = v
            return out, pos
        if major == 6:
            if val != 42:
                raise BdaslError("malformed_cbor", f"forbidden CBOR tag {val}")
            inner, pos = _rec(pos)
            if not isinstance(inner, bytes):
                raise BdaslError("malformed_cbor", "tag-42 content must be bytes")
            return _validate_tag42_payload(inner, require_blake3=require_blake3), pos
        if major == 7:
            if val == 20:
                return False, pos
            if val == 21:
                return True, pos
            if val == 22:
                return None, pos
            raise BdaslError("malformed_cbor", f"forbidden simple value / float {val}")
        raise BdaslError("malformed_cbor", f"unknown major type {major}")

    val, end = _rec(0)
    if end != len(buf):
        raise BdaslError("noncanonical_cbor", f"trailing bytes: {len(buf) - end}")
    return val


def encode_drisl(val: Any) -> bytes:
    if isinstance(val, bool):
        return bytes([0xF5 if val else 0xF4])
    if val is None:
        return bytes([0xF6])
    if isinstance(val, int):
        if val >= 0:
            if val >= (1 << 63):
                raise BdaslError("malformed_cbor", "signed i64 overflow")
            return _encode_head(0, val)
        if val < -(1 << 63):
            raise BdaslError("malformed_cbor", "signed i64 underflow")
        return _encode_head(1, -1 - val)
    if isinstance(val, bytes):
        return _encode_head(2, len(val)) + val
    if isinstance(val, str):
        raw = val.encode("utf-8")
        return _encode_head(3, len(raw)) + raw
    if isinstance(val, list):
        return _encode_head(4, len(val)) + b"".join(encode_drisl(x) for x in val)
    if isinstance(val, dict):
        items = sorted(((encode_drisl(k), v) for k, v in val.items()), key=lambda kv: kv[0])
        return _encode_head(5, len(items)) + b"".join(k_enc + encode_drisl(v) for k_enc, v in items)
    if isinstance(val, CidLink):
        payload = b"\x00" + val.cid_bytes
        return _encode_head(6, 42) + _encode_head(2, len(payload)) + payload
    raise BdaslError("malformed_cbor", f"unsupported value type: {type(val)}")


def authenticate_bag(
    pinned_root: CidLink,
    store: dict[bytes, bytes],
    *,
    allow_opaque: bool,
) -> dict[str, Any]:
    """Authenticate a caller-pinned BDASL BLAKE3 root CID and all reachable
    member objects and consumed residual raw blobs."""
    root_cid = validate_bdasl_cid_bytes(pinned_root.cid_bytes, require_blake3=True)
    if root_cid.codec != CODEC_DRISL:
        raise BdaslError("raw_as_object", f"pinned root must have DRISL object codec 0x71, got 0x{root_cid.codec:02x}")
    if root_cid.cid_bytes not in store:
        raise BdaslError("missing_root", f"pinned root {root_cid.base32()} missing from store")
    bag_wire = store[root_cid.cid_bytes]
    actual_root = blake3_object_cid(bag_wire)
    if actual_root != root_cid:
        raise BdaslError("digest_mismatch", f"root BLAKE3 mismatch: expected {root_cid.base32()}, got {actual_root.base32()}")

    bag = decode_drisl(bag_wire, require_blake3=True)
    if encode_drisl(bag) != bag_wire:
        raise BdaslError("noncanonical_cbor", "bag root wire did not re-encode identically")
    if not isinstance(bag, list) or len(bag) != 2 or bag[0] != "silmaril/function-bag/v1":
        raise BdaslError("foreign_schema", f"unexpected bag schema tag: {bag[0] if isinstance(bag, list) and bag else bag}")
    body = bag[1]
    if not isinstance(body, list) or len(body) != 8:
        raise BdaslError("foreign_schema", "invalid bag body arity")
    bag_name, _prov, members, _wires, _imports, exports, residuals, _anns = body

    resolved: dict[tuple[int, int], tuple[str, Any, str]] = {}
    for entry in members:
        logical_id, declared_type, link = entry
        if not isinstance(link, CidLink):
            raise BdaslError("malformed_cid", f"member {logical_id}: expected CID link")
        validate_bdasl_cid_bytes(link.cid_bytes, require_blake3=True)
        if link.codec != CODEC_DRISL:
            raise BdaslError("raw_as_object", f"member {logical_id}: expected DRISL object CID (0x71), got 0x{link.codec:02x}")
        if link.cid_bytes not in store:
            raise BdaslError("missing_member", f"member {logical_id}: dangling link {link.base32()}")
        fn_wire = store[link.cid_bytes]
        expected_cid = blake3_object_cid(fn_wire)
        if expected_cid != link:
            raise BdaslError("digest_mismatch", f"member {logical_id}: BLAKE3 mismatch")
        fn = decode_drisl(fn_wire, require_blake3=True)
        if encode_drisl(fn) != fn_wire:
            raise BdaslError("noncanonical_cbor", f"member {logical_id}: function wire did not re-encode identically")
        if not isinstance(fn, list) or len(fn) != 2 or fn[0] != "silmaril/asm-function/v1":
            raise BdaslError("foreign_schema", f"member {logical_id}: foreign or invalid function schema")
        fn_id, fn_type, _fn_prov, fn_impl, _claims, _fn_anns = fn[1]
        if fn_id != logical_id:
            raise BdaslError("id_mismatch", f"member {logical_id}: logical ID mismatch ({fn_id})")
        if fn_type != declared_type:
            raise BdaslError("interface_mismatch", f"member {logical_id}: declared ABI/type mismatch")

        ir_env = None
        if fn_impl[0] == "ir":
            ir_env = fn_impl[1]
        elif fn_impl[0] == "paired":
            ir_env = fn_impl[4]
        if ir_env is not None:
            if ir_env[0] != "silmaril/ir/v1":
                raise BdaslError("foreign_schema", f"member {logical_id}: unexpected IR envelope version {ir_env[0]}")
            dialect = ir_env[1][0]
            if dialect == "silmaril/ir/opaque/v1" and not allow_opaque:
                raise BdaslError("opaque_rejected", f"member {logical_id}: opaque IR rejected under strict policy")
            if dialect not in (
                "silmaril/ir/scalar-expr/v1",
                "silmaril/ir/scalar-cfg/v1",
                "silmaril/ir/opaque/v1",
            ):
                raise BdaslError("foreign_schema", f"member {logical_id}: unknown IR dialect {dialect}")
            if ir_env[1][2] != fn_type[0]:
                raise BdaslError("interface_mismatch", f"member {logical_id}: IR TypeSig disagrees with FuncType.typeSig")
        resolved[tuple(logical_id)] = (link.base32(), fn_type, fn_impl[0])

    # Authenticate every consumed raw blob link referenced by residual entries
    authenticated_blobs: list[str] = []
    for res in residuals:
        _owner, label, opt_blob, _reason = res
        if opt_blob is not None:
            if not (isinstance(opt_blob, list) and len(opt_blob) == 2 and opt_blob[0] == "some"):
                raise BdaslError("foreign_schema", f"residual {label}: malformed option")
            blink = opt_blob[1]
            if not isinstance(blink, CidLink):
                raise BdaslError("malformed_cid", f"residual {label}: expected CID link")
            validate_bdasl_cid_bytes(blink.cid_bytes, require_blake3=True)
            if blink.codec != CODEC_RAW:
                raise BdaslError("object_as_raw", f"residual {label}: expected raw blob CID (0x55), got 0x{blink.codec:02x}")
            if blink.cid_bytes not in store:
                raise BdaslError("missing_blob", f"residual {label}: dangling raw blob {blink.base32()}")
            blob_bytes = store[blink.cid_bytes]
            if blake3_raw_cid(blob_bytes) != blink:
                raise BdaslError("digest_mismatch", f"residual {label}: raw blob BLAKE3 mismatch")
            authenticated_blobs.append(blink.base32())

    for exp in exports:
        _port, tgt, _from_site, _sym, exp_type = exp
        if tuple(tgt) not in resolved:
            raise BdaslError("interface_mismatch", f"export target {tgt} missing from members")
        if resolved[tuple(tgt)][1] != exp_type:
            raise BdaslError("interface_mismatch", f"export interface disagrees with resolved member {tgt}")

    return {
        "bag_name": bag_name,
        "root_cid": root_cid.base32(),
        "members": resolved,
        "blobs": authenticated_blobs,
    }


def parse_fixture_lean(text: str) -> dict[str, tuple[CidLink, bytes]]:
    """Parse exact pinned `(CidLink, wire_bytes)` bindings directly from
    `Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean` so Lean and this
    external checker share a single source of truth with zero copy drift."""
    digests: dict[str, bytes] = {}
    for m in re.finditer(r"def\s+(\w+)Digest\s*:\s*List UInt8\s*:=\s*\[([^\]]+)\]", text):
        name, body = m.group(1), m.group(2)
        digests[name] = bytes(int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]{2}", body))
    wires: dict[str, bytes] = {}
    for m in re.finditer(r"def\s+(\w+)Wire\s*:\s*ByteArray\s*:=\s*⟨#\[([^\]]+)\]⟩", text):
        name, body = m.group(1), m.group(2)
        wires[name] = bytes(int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]{2}", body))
    expected_names = {
        "threadsafe",
        "get4",
        "ogLeafPairBag",
        "validJulianDay",
        "computeYMD",
        "julianDayCallBag",
    }
    if set(digests.keys()) != expected_names or set(wires.keys()) != expected_names:
        raise BdaslError(
            "stale_handoff",
            f"BdaslFixture.lean missing entries: digests={sorted(digests)}, wires={sorted(wires)}",
        )
    out: dict[str, tuple[CidLink, bytes]] = {}
    for name in expected_names:
        cid = validate_bdasl_cid_bytes(bytes([0x01, CODEC_DRISL, MH_BLAKE3, DIGEST_LEN]) + digests[name])
        out[name] = (cid, wires[name])
    return out


def load_fixture_from_lean(path: pathlib.Path = FIXTURE_LEAN) -> dict[str, tuple[CidLink, bytes]]:
    return parse_fixture_lean(path.read_text(encoding="utf-8"))


def verify_live_lean(fixture: dict[str, tuple[CidLink, bytes]]) -> None:
    snippet = """
import Silmaril.Elf.Corpus.SqliteDaslBag.BdaslFixture
import Silmaril.Formats.Cbor.Drisl.Cid.Defs
open Silmaril.Elf.Corpus.SqliteDaslBag.BdaslFixture
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.Formats.Dasl.FunctionBag.Wire
open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Dasl
def toHex (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.flatMap fun b =>
    [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])
def cidStr (c : Wire.BdaslCid) : String := (Cid.codec .bdasl).render c
#eval IO.println s!"threadsafe_cid={cidStr threadsafeCid}"
#eval IO.println s!"threadsafe_wire={toHex (bdaslBytes (threadsafeObj (Name := Wire.BdaslCid)).toDasl)}"
#eval IO.println s!"get4_cid={cidStr get4Cid}"
#eval IO.println s!"get4_wire={toHex (bdaslBytes (get4Obj (Name := Wire.BdaslCid)).toDasl)}"
#eval IO.println s!"ogLeafPairBag_cid={cidStr ogLeafPairBagCid}"
#eval IO.println s!"ogLeafPairBag_wire={toHex (bdaslBytes ogLeafPairManifest.toDasl)}"
#eval IO.println s!"validJulianDay_cid={cidStr validJulianDayCid}"
#eval IO.println s!"validJulianDay_wire={toHex (bdaslBytes (validJulianDayObj (Name := Wire.BdaslCid)).toDasl)}"
#eval IO.println s!"computeYMD_cid={cidStr computeYMDCid}"
#eval IO.println s!"computeYMD_wire={toHex (bdaslBytes (computeYMDObj (Name := Wire.BdaslCid)).toDasl)}"
#eval IO.println s!"julianDayCallBag_cid={cidStr julianDayCallBagCid}"
#eval IO.println s!"julianDayCallBag_wire={toHex (bdaslBytes julianDayCallManifest.toDasl)}"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        text=True,
        capture_output=True,
        check=True,
        cwd=str(REPO_ROOT),
    )
    obs: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            obs[k.strip()] = v.strip()
    for name, (cid, wire) in fixture.items():
        if obs.get(f"{name}_cid") != cid.base32():
            raise BdaslError("stale_handoff", f"live Lean CID mismatch for {name}")
        if obs.get(f"{name}_wire") != wire.hex():
            raise BdaslError("stale_handoff", f"live Lean canonical wire mismatch for {name}")


def verify_all(fixture_path: pathlib.Path = FIXTURE_LEAN, *, check_lean: bool = False) -> None:
    blake3_ref.selftest()
    fixture = load_fixture_from_lean(fixture_path)

    og_store = {
        fixture["ogLeafPairBag"][0].cid_bytes: fixture["ogLeafPairBag"][1],
        fixture["get4"][0].cid_bytes: fixture["get4"][1],
        fixture["threadsafe"][0].cid_bytes: fixture["threadsafe"][1],
    }
    og_res = authenticate_bag(fixture["ogLeafPairBag"][0], og_store, allow_opaque=False)
    assert og_res["bag_name"] == "sqlite-3541-og-leaf-pair"
    assert set(og_res["members"].keys()) == {(0, 1294), (0, 2854)}

    jd_store = {
        fixture["julianDayCallBag"][0].cid_bytes: fixture["julianDayCallBag"][1],
        fixture["validJulianDay"][0].cid_bytes: fixture["validJulianDay"][1],
        fixture["computeYMD"][0].cid_bytes: fixture["computeYMD"][1],
    }
    jd_res = authenticate_bag(fixture["julianDayCallBag"][0], jd_store, allow_opaque=True)
    assert jd_res["bag_name"] == "sqlite-3541-julian-day-call-bag"
    assert set(jd_res["members"].keys()) == {(0, 25), (1, 1079)}

    if check_lean:
        verify_live_lean(fixture)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-lean", action="store_true", help="Cross-check live Lean canonical BDASL bytes")
    args = parser.parse_args()
    verify_all(check_lean=args.check_lean)
    print("OK: external BDASL BLAKE3 authentication of BdaslFixture.lean passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
