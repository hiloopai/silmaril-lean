module

public import Silmaril.Dwarf.Info.Legality.Sibling
import Silmaril.Dwarf.Info.Traversal.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Legality

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Legality

variable {n : Nat} {xs : List Event} {x : Event} {d : Die} {u : DebugUnit} {r : Reference}

theorem following_iff : following n xs = some x ↔ Following n xs x := by
  constructor
  · induction xs generalizing n with
    | nil => simp [following]
    | cons y ys ih =>
      cases n with
      | zero => intro h; cases h; exact .here
      | succ k =>
        cases y with
        | close => exact fun h => .close (ih h)
        | entry b =>
          cases c : b.children <;> simp only [following, c, Bool.false_eq_true, ↓reduceIte]
          · exact fun h => .leaf c (ih h)
          · exact fun h => .branch c (ih h)
  · intro rel
    induction rel <;> simp_all [following]

private theorem member (h : Following n xs x) : x ∈ xs := by
  induction h <;> simp_all

private theorem suffix (ok : after d xs = some x) :
    ∃ before rest, xs = before ++ .entry d :: rest ∧
      Following (if d.children then 1 else 0) rest x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [after] at ok
    split at ok
    · subst y; exact ⟨[], ys, rfl, following_iff.mp ok⟩
    · obtain ⟨before, rest, eq, rel⟩ := ih ok
      exact ⟨y :: before, rest, by simp [eq], rel⟩

theorem sibling_sound (ok : sibling u d r = .ok x) : Sibling u d r x := by
  unfold sibling at ok
  cases s : after d u.body with
  | none => simp [s] at ok
  | some y =>
    simp only [s] at ok
    split at ok
    · rename_i h
      cases ok
      exact ⟨h.1, h.2, suffix s⟩
    · contradiction

variable {p : Profile} {e : Wire.Endian} {sections : Sections} {obj : Nat} {sp : Space}
variable {idx : Traversal.Index}

theorem event_start (bytes : Traversal.Complete p e sections obj sp idx) (hu : u ∈ idx.units)
    (hx : x ∈ .entry u.root :: u.body) :
    idx.atStart (Traversal.Record.event u.header.id x).extent.start = some (.event u.header.id x) := by
  apply (Traversal.atStart_iff bytes).mpr
  refine ⟨List.mem_flatMap.mpr ⟨u, hu, ?_⟩, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem sibling_start (bytes : Traversal.Complete p e sections obj sp idx) (hu : u ∈ idx.units)
    (rel : Sibling u d r x) :
    ∃ i, Points u.header.id r i ∧ idx.atStart i = some (.event u.header.id x) := by
  obtain ⟨_, ptr, before, rest, eq, next⟩ := rel
  refine ⟨_, ptr, event_start bytes hu ?_⟩
  simp [eq, member next]

end Silmaril.Proofs.Dwarf.Info.Legality
