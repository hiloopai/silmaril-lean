module

import Silmaril.Formats.Cbor.Sax.Token.Thms

/-! # Checked token boundaries -/

open Silmaril.Formats.Cbor.Sax.Token

example : read (.more .start) [0x19, 0x03] = some (.more (.argument 0x19 0 [3])) := by decide
example : step (.argument 0x19 0 [3]) 0xE8 = some (.token (.uint 1000)) := by decide
example : read (.more .start) [0x42, 0xFF] = some (.more (.payload false 0 [0xFF])) := by decide
example : step (.payload false 0 [0xFF]) 0 = some (.token (.bytes [0xFF, 0])) := by decide
example : read (.more .start) [0xA1] = some (.token (.beginMap (some 1))) := by decide
example : read (.more .start) [0xA1, 0] = none := by decide
example : read (.more .start) [0xF9, 0x80, 0] = some (.token (.float 2 0x8000)) := by decide
example : read (.more .start) [0xF8, 32] = some (.token (.simple 32)) := by decide
example : read (.more .start) [0xF8, 31] = none := by decide
example : read (.more .start) [0x18, 0] = none := by decide
example : read (.more .start) [0x58, 0] = none := by decide
example : read (.more .start) [0x1C] = none := by decide
example : read (.more .start) [0x9F] = none := by decide
example : read (.more .start) [0xFF] = none := by decide
