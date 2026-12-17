module

import Silmaril.Dwarf.Info.GnuViews.Thms

/-! # GNU views on section bytes, with no location lists or line table -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def fixture (tag : UInt8) (specs payload : List UInt8) : Sections :=
  let table := [1, 0x11, 1, 0, 0, 2, tag, 0] ++ specs ++ [0, 0, 0]
  let data := [UInt8.ofNat (11 + payload.length), 0, 0, 0, 5, 0, 1, 4, 0, 0, 0, 0, 1, 2] ++ payload ++ [0]
  fun k => if k == .abbrev then some ⟨table.toArray⟩ else if k == .info then some ⟨data.toArray⟩ else none

private def raw (s : Sections) (p : Profile := .gnuViews) :=
  (Traversal.decode p .little s 0 .info).isOk

private def pairs (s : Sections) : Option (List GnuViews.Pair) := do
  let idx ← (GnuViews.decode .little s 0 .info).toOption
  return idx.units.flatMap fun u => u.entries.flatMap fun d =>
    d.attrs.filterMap (GnuViews.project u.header d)

private def location (tag : UInt8) :=
  fixture tag [2, 0x17, 0xb7, 0x42, 0x17] [18, 0, 0, 0, 12, 0, 0, 0]

example : raw (location 5) .standard = false := by decide +kernel
example : raw (location 5) .gnuFlags = false := by decide +kernel
example : pairs (location 5) = some [.locations 12 18] := by decide +kernel
example : pairs (location 0x34) = some [.locations 12 18] := by decide +kernel
example : raw (location 0x24) := by decide +kernel
example : pairs (location 0x24) = none := by decide +kernel

-- Absence of the referenced section does not prevent raw retention.
example : location 5 .loclists = none := by decide +kernel
example : pairs (fixture 0x34 [0xb7, 0x42, 0x17, 2, 0x17] [255, 255, 255, 255, 0, 0, 0, 0]) =
    some [.locations 0xffffffff 0] := by decide +kernel

private def alone := fixture 5 [0xb7, 0x42, 0x17] [12, 0, 0, 0]
private def expression := fixture 5 [0xb7, 0x42, 0x17, 2, 0x18] [12, 0, 0, 0, 1, 0x50]

example : raw alone := by decide +kernel
example : pairs alone = none := by decide +kernel
example : raw expression := by decide +kernel
example : pairs expression = none := by decide +kernel
example : pairs (fixture 5 [] []) = some [] := by decide +kernel

-- A wrong or missing final form, duplicate name, or unrelated vendor code fails.
example : raw (fixture 5 [0xb7, 0x42, 0x22] [1]) = false := by decide +kernel
example : raw (fixture 5 [0xb7, 0x42, 0x17] [1, 2]) = false := by decide +kernel
example : raw (fixture 5 [0xb7, 0x42, 0x17, 0xb7, 0x42, 0x17] (List.replicate 8 0)) = false := by
  decide +kernel
example : raw (fixture 5 [0xb9, 0x42, 0x0b] [1]) = false := by decide +kernel

private def inlineSite (selector : UInt8) :=
  fixture 0x1d [0x52, 1, 0xb8, 0x42, 0x16] [0, 16, 0, 0, selector, 5]

example : pairs (inlineSite 0x0b) = some [.inlineEntry 5 4096] := by decide +kernel
example : raw (inlineSite 0x0f) = false := by decide +kernel
example : raw (inlineSite 0x0b) .gnuFlags = false := by decide +kernel
example : pairs (fixture 0x1d [0xb8, 0x42, 0x0b, 0x52, 0x0b] [5, 6]) = none := by decide +kernel
example : attributeClass .gnuViews .v4 0x2137 0x17 = none := by decide +kernel
example : attributeClass .gnuViews .v4 0x2138 0x0b = none := by decide +kernel
example : attributeClass .gnuViews .v5 0x2134 0x19 = some .flag := by decide +kernel

example {p e src obj sp idx u d a} [GnuViews.Original p] (old : p ≠ Profile.gnuViews)
    (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) :
    ¬ (a.name = 0x2137 ∨ a.name = 0x2138) :=
  fun name => old (GnuViews.raw trace hu hd ha name).1
