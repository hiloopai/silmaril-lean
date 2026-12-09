module

import Silmaril.Formats.Cbor.Events.Definite.Thms

/-! # Checked boundaries of the definite event language -/

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Events.Definite

-- A tag leaves its content due. A compound key and a simple value complete one pair.
example : run initial [.beginMap (some 1), .tag 42] =
    some (.items 1 (.endMap 1 .done)) := by decide
example : valid [.beginMap (some 1), .tag 42, .beginArray (some 0), .endArray (some 0),
    .simple 23, .endMap (some 1)] = true := by decide

-- Structural errors that a check of the encoded bytes alone could miss.
example : valid [.beginArray (some 0)] = false := by decide
example : valid [.beginArray (some 0), .endMap (some 0)] = false := by decide
example : valid [.beginArray (some 1), .uint 1, .endArray (some 2)] = false := by decide
example : valid [.beginMap (some 1), .uint 1, .endMap (some 1)] = false := by decide
example : valid [.tag 1] = false := by decide
example : valid [.uint 0, .uint 1] = false := by decide
example : valid [.beginArray none, .endArray none] = false := by decide
example : valid [.simple 24] = false := by decide
example : valid [.float 2 65536] = false := by decide
example : valid [.uint (2 ^ 64)] = false := by decide

-- The inverse keeps duplicate keys and raw text.
example : ofEvents [.beginMap (some 2), .uint 0, .text [0xFF], .uint 0, .simple 22,
    .endMap (some 2)] = some (.map [(.uint 0, .text [0xFF]), (.uint 0, .simple 22)]) := rfl
