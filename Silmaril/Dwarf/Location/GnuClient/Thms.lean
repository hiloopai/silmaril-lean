module

public import Silmaril.Dwarf.Location.GnuClient.Defs
import Silmaril.Proofs.Dwarf.Location.GnuClient.Decode
import Silmaril.Proofs.Dwarf.Location.GnuClient.Layout

/-! # From physical DWARF sections to GNU local variable claims -/

public section

namespace Silmaril.Dwarf.Location.GnuClient

/-- Sorting the declarations preserves every checked same-DIE pair. -/
theorem claims_iff {u : Info.DebugUnit} {r : Claim} : r ∈ claims u ↔ Declared u r :=
  Proofs.Dwarf.Location.GnuClient.claims_iff

/-- The traversal succeeds exactly on a complete tiling with the given owners. -/
theorem walk_iff (ctx : Context) (low : Nat) (c : Wire.Cursor) (rs : List Claim)
    (bs : List Binding) :
    walk ctx low c rs = .ok bs ↔ Layout ctx low c bs ∧ bs.map Binding.owner = rs :=
  Proofs.Dwarf.Location.GnuClient.walk_iff ctx low c rs bs

variable {src : Info.Sections} {obj : Nat} {idx : Index}

/-- Physical sections, CU context, companions and all packet boundaries are checked. -/
theorem complete (h : decode src obj = .ok idx) : Complete src obj idx :=
  Proofs.Dwarf.Location.GnuClient.complete h

/-- Even an independently established interpretation of these physical
sections agrees on the CU, owner order, offsets, rows and expressions. -/
theorem unique {alt : Index} (h : Complete src obj idx) (k : Complete src obj alt) : idx = alt :=
  Proofs.Dwarf.Location.GnuClient.unique h k

/-- Distinct accepted GNU owners cannot share either stream start. -/
theorem no_alias (h : Complete src obj idx) {a b : Binding}
    (ha : a ∈ idx.bindings) (hb : b ∈ idx.bindings)
    (alias : a.owner.views = b.owner.views ∨ a.owner.listPos = b.owner.listPos) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, layout, _⟩ := h
  exact Proofs.Dwarf.Location.GnuClient.no_alias layout ha hb alias

end Silmaril.Dwarf.Location.GnuClient
