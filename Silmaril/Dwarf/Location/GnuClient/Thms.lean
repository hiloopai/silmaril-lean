module

public import Silmaril.Dwarf.Location.GnuClient.Defs
import Silmaril.Proofs.Dwarf.Location.GnuClient.Decode
import Silmaril.Proofs.Dwarf.Location.GnuClient.Layout
import Silmaril.Proofs.Dwarf.Location.GnuClient.Lookup
import Silmaril.Dwarf.Location.GnuViews.Thms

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

variable {pos : Nat} {b : Binding}

/-- Exact owner lookup by absolute DIE start, with no first-match ambiguity. -/
theorem lookup_iff (h : Complete src obj idx) :
    idx.lookup pos = some b ↔ b ∈ idx.bindings ∧ b.owner.die.pos = pos :=
  Proofs.Dwarf.Location.GnuClient.lookup_iff h

/-- Every DIE bearing DW_AT_GNU_locviews has a binding. -/
theorem covered (h : Complete src obj idx) {d : Info.Die} (hd : d ∈ idx.unit.entries)
    {a : Info.Attribute} (present : d.attribute 0x2137 = some a) :
    ∃ b, idx.lookup d.pos = some b ∧ b.owner.die = d ∧ b.owner.pair.source = a :=
  Proofs.Dwarf.Location.GnuClient.covered h hd present

/-- Recover the Info record and the existing GNU list grammar with a derived prefix. -/
theorem linked (h : Complete src obj idx) (hit : idx.lookup pos = some b) :
    Linked src obj idx.unit pos b :=
  Proofs.Dwarf.Location.GnuClient.linked h hit

/-- End-to-end structural and pointwise value evidence. The expected value,
logical point, scope and frame correspondence must come from the client. -/
theorem verified (read : decode src obj = .ok idx) (hit : idx.lookup pos = some b)
    {point : Option GnuViews.Point} {frames : Locations} {scope : List Span}
    {m : Machine} {base fuel : Nat} {e : Expected}
    (ok : b.locals.check point frames scope m base fuel e = .ok true) :
    Linked src obj idx.unit pos b ∧
      ∃ p, point = some p ∧ b.locals.TrueAt p frames scope m base fuel e :=
  ⟨linked (complete read) hit, GnuViews.check_sound _ _ _ _ _ _ _ _ ok⟩

end Silmaril.Dwarf.Location.GnuClient
