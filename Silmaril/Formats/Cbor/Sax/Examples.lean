module

import Silmaril.Formats.Cbor.Sax.Thms

/-! # Delivery order, EOF, and boundaries of the CBOR SAX profile -/

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Sax

-- The opening token is already observable while its child is missing.
example : step initial 0x81 =
    (.ok ⟨.items 0 (.endArray 1 .done), .start⟩, [.beginArray (some 1)]) := rfl

-- Split an argument and a payload, including an empty chunk. The string's
-- last byte completes three nested containers.
example : machine.runChunks [[0x81, 0xA1, 0x18], [], [42, 0x81, 0x42, 0xFF], [0]] =
    (.ok (), [.beginArray (some 1), .beginMap (some 1), .uint 42, .beginArray (some 1),
      .bytes [0xFF, 0], .endArray (some 1), .endMap (some 1), .endArray (some 1)]) := rfl

-- Compound keys and empty containers. A tag has no closing event.
example : parse [0xA1, 0x80, 0xC2, 0x40] =
    some [.beginMap (some 1), .beginArray (some 0), .endArray (some 0), .tag 2, .bytes [],
      .endMap (some 1)] := by decide
example : parse [0xA2, 0, 0x61, 0xFF, 0, 0xF6] =
    some [.beginMap (some 2), .uint 0, .text [0xFF], .uint 0, .simple 22,
      .endMap (some 2)] := by decide

-- Diagnostics preserve the delivered prefix, including on a failing chunk.
example : machine.run [] = (.error .unexpectedEof, []) := rfl
example : machine.run [0xA1, 0] =
    (.error .unexpectedEof, [.beginMap (some 1), .uint 0]) := rfl
example : machine.run [0xC1, 0x19, 0] = (.error .unexpectedEof, [.tag 1]) := rfl
example : machine.run [0x82, 0, 0xFF, 1] =
    (.error .invalidToken, [.beginArray (some 2), .uint 0]) := rfl
example : machine.run [0x80, 0] =
    (.error .trailingData, [.beginArray (some 0), .endArray (some 0)]) := rfl

-- Raw event decoding accepts these inputs. The shortest-head definite reader rejects them.
example : decodeEvents [0x18, 0] = some [.uint 0] ∧ parse [0x18, 0] = none := by decide
example : decodeEvents [0x9F, 0xFF] = some [.beginArray none, .endArray none] ∧
    parse [0x9F, 0xFF] = none := by decide

-- The generic chunk law covers every split, including errors.
example (chunks : List (List UInt8)) : machine.runChunks chunks = machine.run chunks.flatten :=
  machine.runChunks_eq chunks
