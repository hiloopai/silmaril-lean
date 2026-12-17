module

public import Silmaril.Dwarf.Location.GnuClient.Defs
import Silmaril.Proofs.Dwarf.Location.GnuClient.Decode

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

end Silmaril.Dwarf.Location.GnuClient
