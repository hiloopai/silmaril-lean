module

import Silmaril.Dwarf.Info.GnuViews.Thms

/-! # Unchanged historic contracts and wide GNU views on complete sections -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

-- Concrete original-profile callers need no extra argument.
example {f : Nat} (ok : attributeClass .gnuViews .v5 0x2138 f = some .constant) :
    f = 0x0b := (GnuViews.entry_view_iff.mp ok).2.2.1

example {p : Profile} {v f c} (old : p ≠ .gnuViewsWide)
    (ok : attributeClass p v 0x2138 f = some c) : f = 0x0b := by
  have : GnuViews.Original p := ⟨old⟩
  exact (GnuViews.entry_view_iff.mp ok).2.2.1

example {p : Profile} (ok : attributeClass p .v5 0x2138 0x05 = some .constant) :
    p = .gnuViewsWide := by
  rcases (GnuViews.entry_view_all.mp ok).2.2 with narrow | wide
  · cases narrow.2
  · exact wide.1

private def fixture (form : UInt8) (values : List UInt8)
    (tag : UInt8 := 0x1d) (pc : Bool := true) : Sections :=
  let ab := [1, 0x11, 1, 0, 0, 2, tag, 0, 0xb8, 0x42, form] ++
    (if pc then [0x52, 0x01] else []) ++ [0, 0, 0]
  let payload := values ++ (if pc then [8, 0, 0, 0] else [])
  let info := [UInt8.ofNat (11 + payload.length), 0, 0, 0, 5, 0, 1, 4, 0, 0, 0, 0, 1, 2] ++ payload ++ [0]
  fun k => if k == .abbrev then some ⟨ab.toArray⟩ else if k == .info then some ⟨info.toArray⟩ else none

private def raw (src : Sections) (p : Profile := .gnuViewsWide) :=
  (Traversal.decode p .little src 0 .info).isOk

private def pairs (src : Sections) : Option (List GnuViews.Wide.Pair) := do
  let idx ← (GnuViews.Wide.decode .little src 0 .info).toOption
  return idx.units.flatMap fun u => u.entries.flatMap fun d =>
    d.attrs.filterMap (GnuViews.Wide.project u.header d)

private def two := fixture 5 [26, 1]

example : raw two .standard = false := by decide +kernel
example : raw two .gnuFlags = false := by decide +kernel
example : raw two .gnuViews = false := by decide +kernel
example : (GnuViews.decode .little two 0 .info).isOk = false := by decide +kernel
example : pairs two = some [.inlineEntry .data2 282 8] := by decide +kernel
example : pairs (fixture 0x0b [255]) = some [.inlineEntry .data1 255 8] := by decide +kernel
example : pairs (fixture 5 [1, 0]) = some [.inlineEntry .data2 1 8] := by decide +kernel
example : pairs (fixture 0x16 [5, 0, 1]) = some [.inlineEntry .data2 256 8] := by decide +kernel
example : pairs (fixture 6 [0, 0, 1, 0]) = some [.inlineEntry .data4 65536 8] := by decide +kernel
example : pairs (fixture 7 (List.replicate 8 255)) =
    some [.inlineEntry .data8 (2 ^ 64 - 1) 8] := by decide +kernel

example : raw (fixture 5 [1]) = false := by decide +kernel
example : raw (fixture 0x16 [0x0f, 1]) = false := by decide +kernel
example : raw (fixture 5 [1, 1] 0x34) := by decide +kernel
example : pairs (fixture 5 [1, 1] 0x34) = none := by decide +kernel
example : pairs (fixture 5 [1, 1] 0x1d false) = none := by decide +kernel
example : attributeClass .gnuViewsWide .v4 0x2138 5 = none := by decide +kernel
example : attributeClass .gnuViewsWide .v5 0x2137 5 = none := by decide +kernel
example : [0x0d, 0x0f, 0x1e, 0x21, 0x17].all
    (fun f => (attributeClass .gnuViewsWide .v5 0x2138 f).isNone) := by decide +kernel

-- Caller-built fields must still fit the specified width.
private def overflow :=
  let h : Header := ⟨⟨0, .info, 0⟩, .v5, .dwarf32, 4, 0, .compile, 21⟩
  let a : Attribute := ⟨0x2138, 5, .unsigned 65536⟩
  let d : Die := ⟨13, 20, some 12, 2, 0x1d, false, [a, ⟨0x52, 1, .unsigned 8⟩]⟩
  GnuViews.Wide.project h d a

example : overflow = none := by decide +kernel
