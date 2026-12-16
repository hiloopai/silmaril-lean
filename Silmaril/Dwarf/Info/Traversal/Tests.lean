module

import Silmaril.Dwarf.Info.Traversal.Thms

/-! # Section boundaries checked by kernel reduction -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def sections (abbr data : List UInt8) (s : Space := .info) : Sections :=
  fun key => if key == .abbrev then some ⟨abbr.toArray⟩
    else if key == s.sectionId then some ⟨data.toArray⟩ else none

private def table : List UInt8 := [2, 0x24, 0, 0, 0, 1, 0x11, 0, 0, 0, 0]
private def cu (off : UInt8) : List UInt8 := [9, 0, 0, 0, 5, 0, 1, 8, off, 0, 0, 0, 1]

private def check (a d : List UInt8) : Except Error Traversal.Index :=
  Traversal.decode .standard .little (sections a d) 0 .info

-- A complete-looking table at 5 is only another declaration inside the first table.
example : (decode .standard .little (sections table (cu 5)) 0 .info).isOk := by decide +kernel
example : (match check table (cu 5) with
    | .error (.missing what) => what == "abbreviation table start"
    | _ => false) = true := by decide +kernel
example : (check (table ++ table) (cu 11 ++ cu 11)).isOk := by decide +kernel
example : (check (table ++ [1, 0x11, 0, 0, 0]) (cu 0)).isOk = false := by decide +kernel
example : (check (table ++ [0]) (cu 0)).isOk = false := by decide +kernel
example : (check table (cu 0 ++ [1])).isOk = false := by decide +kernel
example : (check [1, 0x11, 0, 0, 1, 0] []).isOk = false := by decide +kernel
example : (check [1, 0x11, 0, 0, 0, 1, 0x11, 0, 0, 0, 0] []).isOk = false := by decide +kernel
example : (check [1, 0x77, 0, 0, 0, 0] []).isOk = false := by decide +kernel
example : (check [] []).isOk := by decide +kernel
example : (Traversal.decode .standard .little (fun _ => none) 0 .info).isOk = false := by
  decide +kernel

-- DW_AT_bit_offset in v4 and a v5 implicit constant. The units use tables in reverse order.
private def mixed := check
  [1, 0x11, 0, 0x0c, 0x0b, 0, 0, 0, 1, 0x11, 0, 0x13, 0x21, 0x7f, 0, 0, 0]
  (cu 8 ++ [9, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1, 0])

example : mixed.toOption.map (fun idx => idx.tables.map Traversal.Table.extent) =
    some [⟨0, 8⟩, ⟨8, 17⟩] := by decide +kernel
example : mixed.toOption.map (fun idx => (idx.tableAt 7, idx.atStart 25)) =
    some (none, none) := by decide +kernel

-- A v4 big-endian type unit. Redundant LEB groups in the null entry belong to its span.
private def tu := sections [1, 0x41, 1, 0, 0, 2, 0x24, 0, 0, 0, 0]
  [0, 0, 0, 23, 0, 4, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 24, 1, 2, 0x80, 0] .types

private def types := Traversal.decode .standard .big tu 2 .types

example : types.toOption.map (fun idx => idx.records.map Traversal.Record.extent) =
    some [⟨0, 23⟩, ⟨23, 24⟩, ⟨24, 25⟩, ⟨25, 27⟩] := by decide +kernel
example : types.toOption.map (fun idx => idx.atStart 25) =
    some (some (.event ⟨2, .types, 0⟩ (.close 25 27))) := by decide +kernel
example : types.toOption.map (fun idx => [1, 26, 27].map idx.atStart) =
    some [none, none, none] := by decide +kernel

private def split := sections table
  [17, 0, 0, 0, 5, 0, 5, 8, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 1]

example : (Traversal.decode .standard .little split 1 .dwo).isOk := by decide +kernel
example : (Traversal.decode .standard .little split 1 .info).isOk = false := by decide +kernel

private def partial4 := check [1, 0x3c, 0, 0, 0, 0] [8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 1]

example : partial4.toOption.map (fun idx => idx.units.map (·.header.kind)) =
    some [.partialUnit] := by decide +kernel

private def splitType := sections [1, 0x41, 1, 0, 0, 2, 0x24, 0, 0, 0, 0]
  [23, 0, 0, 0, 5, 0, 6, 8, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 1, 2, 0]

example : (Traversal.decode .standard .little splitType 1 .dwo).isOk := by decide +kernel

-- A negative lookup excludes every complete interpretation of these bytes.
example {p : Profile} {e : Wire.Endian} {src : Sections} {obj n : Nat} {s : Space}
    {a b : Traversal.Index} (ok : Traversal.decode p e src obj s = .ok a)
    (miss : a.atStart n = none) (h : Traversal.Complete p e src obj s b)
    (r : Traversal.Record) (mem : r ∈ b.records) : r.extent.start ≠ n := by
  intro eq
  have found := (Traversal.atStart_exact ok).mpr ⟨b, h, mem, eq⟩
  rw [miss] at found
  contradiction
