module

import Silmaril.Formats.ValueChain.Thms
import Silmaril.Formats.Cbor.Drisl.Model.Thms
meta import Silmaril.Formats.ValueChain.Defs

/-! Checked examples of the JSON → DASL → CBOR chain: composition from JSON
bytes to CBOR bytes and back, failures (`none`) and normalizations (distinct
inputs, equal outputs).

`example`s are checked by the kernel.  Inputs whose evaluation needs `String`
equality (duplicate-key checks on objects) or `Nat.repr` (decimals with a
negative exponent) do not reduce in the kernel under the module system; those
are `#guard` checks, evaluated by the compiler at build time. -/

namespace Silmaril.Formats.ValueChain

open Silmaril.Formats.Cbor.Drisl

private def utf8 (input : String) : Bytes := ⟨input.toUTF8⟩

/-- JSON bytes → JSON AST → DASL → CBOR item → bytes, in member order. -/
private def jsonBytesToCbor? (input : String) : Option (List UInt8) :=
  (JsonWire.parse? (utf8 input)).bind fun json => (jsonToCbor? emptyCid json).map Cbor.Value.encode

/-- JSON bytes → … → CBOR bytes with DRISL key order. -/
private def jsonBytesToCanonicalCbor? (input : String) : Option (List UInt8) :=
  (JsonWire.parse? (utf8 input)).bind fun json =>
    (jsonToDasl? json).map fun value => (daslToCanonicalCbor emptyCid value).encode

/-- Canonical DRISL bytes → DASL → JSON AST → JSON bytes. -/
private def cborBytesToJson? (bytes : List UInt8) : Option Bytes :=
  ((parseCbor? drislCbor emptyCid bytes).bind daslToJson?).map JsonWire.encode

/-! ## Composition, end to end -/

/-- An array of every JSON scalar kind: `1e2` becomes the CBOR integer `0x18 0x64`. -/
example : jsonBytesToCbor? "[1e2,true,null,\"x\",-7]" =
    some [0x85, 0x18, 0x64, 0xF5, 0xF6, 0x61, 0x78, 0x26] := by
  decide +kernel

/-- Reading canonical bytes back gives the JSON normal form `[100,…]`. -/
example : (parseCbor? drislCbor emptyCid [0x84, 0x18, 0x64, 0xF5, 0xF6, 0x26]).bind daslToJson? =
    JsonWire.parse? (utf8 "[100,true,null,-7]") := by
  rfl

#guard cborBytesToJson? [0x85, 0x18, 0x64, 0xF5, 0xF6, 0x61, 0x78, 0x26] =
  (JsonWire.parse? (utf8 "[100,true,null,\"x\",-7]")).map JsonWire.encode
#guard jsonBytesToCbor? "{\"a\":1e2,\"b\":[true,null,\"x\"]}" =
  some [0xA2, 0x61, 0x61, 0x18, 0x64, 0x61, 0x62, 0x83, 0xF5, 0xF6, 0x61, 0x78]
#guard ((jsonBytesToCbor? "{\"a\":1e2,\"b\":[true,null,\"x\"]}").bind cborBytesToJson?).map
    (fun bytes => String.fromUTF8? bytes.data) =
  some ((JsonWire.parse? (utf8 "{\"a\":100,\"b\":[true,null,\"x\"]}")).map
    (fun json => String.fromUTF8? (JsonWire.encode json).data)).join

/-! ## Normalizations -/

/-- `1e2` and `100` collide in DASL and in every later carrier. -/
example : jsonBytesToCbor? "1e2" = jsonBytesToCbor? "100" ∧ jsonBytesToCbor? "100" = some [0x18, 0x64] := by
  decide +kernel

#guard jsonBytesToCbor? "1.0" = some [0x01]
#guard jsonBytesToCbor? "2.5" = some [0xFB, 0x40, 0x04, 0, 0, 0, 0, 0, 0]
#guard jsonBytesToCbor? "25e-1" = jsonBytesToCbor? "2.5"

-- Member order is kept by the raw writer and normalized by the canonical writer.
#guard jsonBytesToCbor? "{\"bb\":1,\"a\":2}" = some [0xA2, 0x62, 0x62, 0x62, 0x01, 0x61, 0x61, 0x02]
#guard jsonBytesToCanonicalCbor? "{\"bb\":1,\"a\":2}" =
  some [0xA2, 0x61, 0x61, 0x02, 0x62, 0x62, 0x62, 0x01]
#guard jsonBytesToCanonicalCbor? "{\"a\":2,\"bb\":1}" = jsonBytesToCanonicalCbor? "{\"bb\":1,\"a\":2}"

/-- Raw CBOR bytes: an overlong head decodes to the same item as the shortest one,
so `rawBytesPER` identifies them; canonical DRISL bytes reject the overlong form. -/
example : (rawBytesPER emptyCid).rel [0x18, 0x01] [0x01] ∧
    ¬ (canonicalBytesPER emptyCid).Dom [0x18, 0x01] := by
  refine ⟨⟨_, _, rfl, rfl, rfl⟩, fun ⟨_, _, h, _⟩ => ?_⟩
  have rejected : (parseCbor? drislCbor emptyCid [0x18, 0x01]).isNone = true := by decide +kernel
  change parseCbor? drislCbor emptyCid [0x18, 0x01] = some _ at h
  simp [h] at rejected

/-! ## Failures -/

/-- No exact DRISL number: `-0` (no negative integer zero) and `2^64` (outside the
CBOR integer range). -/
example : jsonBytesToCbor? "-0" = none ∧ jsonBytesToCbor? "18446744073709551616" = none := by
  decide +kernel

-- `0.1` is not dyadic, so it has no exact binary64 value.
#guard jsonBytesToCbor? "0.1" = none

/-- Unpaired surrogates have no Unicode string. -/
example : jsonBytesToCbor? "\"\\uD800\"" = none ∧ jsonBytesToCbor? "[\"\\uDC00\"]" = none := by
  decide +kernel

-- Duplicate keys are JSON syntax but not DASL items.
#guard jsonBytesToCbor? "{\"a\":1,\"a\":2}" = none

/-- DASL bytes (here `h'00'`) have no JSON spelling; half-precision floats are CBOR
but not DRISL. -/
example : cborBytesToJson? [0x41, 0x00] = none ∧ cborBytesToJson? [0xF9, 0x3C, 0x00] = none := by
  decide +kernel

end Silmaril.Formats.ValueChain
