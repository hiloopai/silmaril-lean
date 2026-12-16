module

import Silmaril.Dwarf.Info.Framing.Thms

/-! # Finite certificates and opaque-name framing by kernel reduction -/

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing

-- GNU_entry_view (0x2138) and GNU_locviews (0x2137), with standard forms.
private def abbr : List UInt8 :=
  [1, 0x11, 1, 0, 0, 2, 0x1d, 0, 0xb8, 0x42, 0x0b, 0xb7, 0x42, 0x17, 0, 0, 0]

private def obj (a body : List UInt8) (offset : UInt8 := 0) : Sections
  | .info =>
    let hdr : List UInt8 := [UInt8.ofNat (8 + body.length), 0, 0, 0, 5, 0, 1, 8, offset, 0, 0, 0]
    some ⟨(hdr ++ body).toArray⟩
  | .abbrev => some ⟨a.toArray⟩
  | _ => none

-- The last byte is an undeclared code, so no whole scan can succeed.
private def source := obj abbr [1, 2, 4, 32, 0, 0, 0, 99]

private def table : Traversal.Table :=
  ⟨⟨0, 17⟩, [⟨1, 0x11, true, []⟩,
    ⟨2, 0x1d, false, [⟨0x2138, 0x0b, none⟩, ⟨0x2137, 0x17, none⟩]⟩]⟩
private def session : Session := ⟨.little, 0, .info, (source .info).getD .empty, [table]⟩
private def owner : UnitId := ⟨0, .info, 0⟩
private def hdr : Header := ⟨owner, .v5, .dwarf32, 8, 0, .compile, 20⟩
private def checkpoint : State := ⟨13, some ⟨hdr, table, 1⟩⟩
private def later : State := ⟨19, some ⟨hdr, table, 1⟩⟩
private def header : Mark := ⟨owner, ⟨0, 12⟩, none⟩
private def root : Mark := ⟨owner, ⟨12, 13⟩, some 1⟩
private def die : Mark := ⟨owner, ⟨13, 19⟩, some 2⟩

private theorem ok_of_some {α : Type} {r : Except Error α} {x : α}
    (h : r.toOption = some x) : r = .ok x := by
  cases r <;> cases h; rfl

private theorem origin : start .standard .little source 0 .info = .ok session :=
  ok_of_some (by decide +kernel)

private theorem first : session.chunk initial 2 13 = .ok ([header, root], checkpoint) :=
  ok_of_some (by decide +kernel)

private theorem second : session.chunk checkpoint 1 13 = .ok ([die], later) :=
  ok_of_some (by decide +kernel)

-- The second proof checks only the segment starting at 13.
example : ∃ s, start .standard .little source 0 .info = .ok s ∧ Answered s 13 (some die) :=
  ⟨session, origin, chunk_answer (.next .zero first) second (by decide) (.inl (by decide))⟩

example : session.scan.isOk = false := by decide +kernel
example : (Traversal.decode .gnuFlags .little source 0 .info).isOk = false := by decide +kernel

private def query (count goal : Nat) : Option Result :=
  (session.begin.probe count goal).toOption.map Prod.fst

example : query 2 13 = some .pending := by decide +kernel
example : query 8 13 = some (.answer (some die)) := by decide +kernel
example : query 8 15 = some (.answer none) := by decide +kernel
example : query 8 19 = none := by decide +kernel
example : query 0 0 = some .pending := by decide +kernel

private def scan (src : Sections) : Except Error (List Mark) := do
  let s ← start .standard .little src 0 .info
  return (← s.scan).1

private def valid := obj abbr [1, 2, 4, 32, 0, 0, 0, 0]
example : (scan valid).toOption = some [header, root, die, ⟨owner, ⟨19, 20⟩, some 0⟩] := by
  decide +kernel
example : (Traversal.decode .gnuFlags .little valid 0 .info).isOk = false := by decide +kernel
example : (scan (obj abbr [1, 0] 5)).isOk = false := by decide +kernel
example : (scan (obj abbr [1, 2, 4])).isOk = false := by decide +kernel
example : (scan (obj abbr [0])).isOk = false := by decide +kernel
example : (scan (obj abbr [1, 0, 0])).isOk = false := by decide +kernel
example : (scan (obj abbr [1])).isOk = false := by decide +kernel
example : (scan (obj [1, 0x11, 0, 0xb8, 0x42, 0x7f, 0, 0, 0] [1])).isOk = false := by
  decide +kernel

private def indirect := [1, 0x11, 0, 0xb8, 0x42, 0x16, 0, 0, 0].map UInt8.ofNat
example : (scan (obj indirect [1, 0x16, 0x21, 0x7f])).isOk := by decide +kernel
example : (scan (obj indirect [1, 0x16, 0x7f, 0])).isOk = false := by decide +kernel

-- The start of the next header is a boundary too. End-of-section is not.
private def doubled : Sections
  | .info => (valid .info).map fun bs => bs ++ bs
  | k => valid k

private def doubleQuery (g : Nat) : Option Result := do
  let s ← (start .standard .little doubled 0 .info).toOption
  let (_, next) ← (s.begin.advance 4 g).toOption
  (next.probe 5 g).toOption.map Prod.fst

example : doubleQuery 20 = some (.answer (some ⟨⟨0, .info, 20⟩, ⟨20, 32⟩, none⟩)) := by
  decide +kernel
example : doubleQuery 40 = some (.answer none) := by decide +kernel
example : doubleQuery 12 = none := by decide +kernel

-- The vendor range is inclusive. Out-of-range unknown names remain errors.
example : (Read.specErrorWith true .standard .v5 [] 0x1fff 0x0b).isSome := by decide +kernel
example : (Read.specErrorWith true .standard .v5 [] 0x2000 0x0b).isNone := by decide +kernel
example : (Read.specErrorWith true .standard .v5 [] 0x3fff 0x0b).isNone := by decide +kernel
example : (Read.specErrorWith true .standard .v5 [] 0x4000 0x0b).isSome := by decide +kernel
example : (Read.specErrorWith true .standard .v4 [] 0x2138 0x21).isSome := by decide +kernel
