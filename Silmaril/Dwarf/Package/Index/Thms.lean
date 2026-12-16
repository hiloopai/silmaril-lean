module

public import Silmaril.Dwarf.Package.Index.Defs
import Silmaril.Proofs.Dwarf.Package.Index.Hash

/-! # Independent proofs of whole-index and complete lookup checks -/

public section
namespace Silmaril.Dwarf.Package.Index

variable {a : Index} {sig row : Nat}

/-- The entire section agrees with the valid, representable row-major image. -/
theorem decode_sound {k : Kind} {e : Wire.Endian} {data : ByteArray}
    (h : decode k e data = .ok a) : a.Encoded k e data :=
  Proofs.Dwarf.Package.Index.decoded h

/-- Every query, including zero and collisions, gives exactly the assigned row. -/
theorem Hash.lookup (h : a.Hash) :
    probe a.slots sig = some row ↔ 0 < row ∧ a.rows[row - 1]? = some sig :=
  Proofs.Dwarf.Package.Index.lookup h

/-- A probe miss certifies absence from the entire matrix. -/
theorem Hash.absent (h : a.Hash) :
    probe a.slots sig = none ↔ sig ∉ a.rows.toList :=
  Proofs.Dwarf.Package.Index.absent h

/-- A signature has at most one one-based row. -/
theorem Hash.unique (h : a.Hash) {i j : Nat}
    (hi : 0 < i ∧ a.rows[i - 1]? = some sig) (hj : 0 < j ∧ a.rows[j - 1]? = some sig) :
    i = j :=
  Option.some.inj ((h.lookup.mpr hi).symm.trans (h.lookup.mpr hj))

end Silmaril.Dwarf.Package.Index
