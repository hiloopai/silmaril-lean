module

public import Silmaril.Dwarf.Location.ByteLists.Grammar.Defs
import Silmaril.Proofs.Dwarf.Location.ByteLists.Grammar
import Silmaril.Proofs.Dwarf.Location.ByteLists.Progress

public section

namespace Silmaril.Proofs.Dwarf.Location.ByteLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.ByteLists
open Wire (Cursor)

theorem boundary_bounds {v : Version} {s : Size} {c r : Cursor} (h : Boundary v s c r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos ≤ r.pos := by
  induction h <;> grind [→ encoded_moves]

private theorem unique_end {v : Version} {s : Size} {c m r : Cursor} {a b : RawList}
    (ha : Encoded v s c a m) (hb : Encoded v s c b r) : m = r := by
  have e := ((readList_iff ..).mpr ha).symm.trans ((readList_iff ..).mpr hb)
  exact congrArg Prod.snd (Except.ok.inj e)

theorem no_interior {v : Version} {s : Size} {origin c r dst : Cursor} {ls : RawList}
    (hc : Boundary v s origin c) (he : Encoded v s c ls r) (hd : Boundary v s origin dst) :
    dst.pos ≤ c.pos ∨ r.pos ≤ dst.pos := by
  induction hc with
  | here =>
    cases hd with
    | here => exact Or.inl (Nat.le_refl _)
    | past list _ later =>
      rw [unique_end he list]; exact Or.inr (boundary_bounds later).2.2
  | past list fwd later ih =>
    cases hd with
    | here => have := boundary_bounds later; omega
    | past prev _ tail =>
      rw [unique_end prev list] at tail
      exact ih he tail

private theorem locate_sound (v : Version) (s : Size) (target n : Nat)
    (c : Cursor) (l : Located) (h : locate v s target n c = .ok l) :
    l.Spec v s c target := by
  induction n generalizing c with
  | zero => cases h
  | succ n ih =>
    rw [locate] at h
    split at h
    · cases h
    · cases result : readList v s c with
      | error e => rw [result] at h; cases h
      | ok pair =>
        obtain ⟨ls, r⟩ := pair
        simp only [result] at h
        have he := (readList_iff ..).mp result
        split at h
        · rename_i eq
          cases h
          exact ⟨.here _, eq.symm, he⟩
        · split at h
          · cases h
          · obtain ⟨path, pos, final⟩ := ih r h
            exact ⟨.past he (encoded_moves _ _ _ _ _ he).2.2 path, pos, final⟩

private theorem locate_complete {v : Version} {s : Size} {origin start : Cursor}
    (path : Boundary v s origin start) (ls : RawList) (r : Cursor)
    (he : Encoded v s start ls r) (n : Nat) (hn : origin.remaining ≤ n) :
    locate v s start.pos n origin = .ok ⟨start, ls, r⟩ := by
  induction path generalizing n with
  | here c =>
    have := encoded_moves _ _ _ _ _ he
    have := r.bounded
    have lt : c.pos < c.limit := by omega
    cases n with
    | zero => unfold Cursor.remaining at hn; omega
    | succ n => simp [locate, show ¬ c.pos ≥ c.limit by omega, (readList_iff ..).mpr he]
  | @past c prior mid dst list fwd later ih =>
    have := encoded_moves _ _ _ _ _ list
    have := encoded_moves _ _ _ _ _ he
    have := r.bounded
    have := boundary_bounds later
    cases n with
    | zero => unfold Cursor.remaining at hn; omega
    | succ n =>
      have enough : mid.remaining ≤ n := by unfold Cursor.remaining at *; omega
      simp [locate, (readList_iff ..).mpr list,
        show ¬ dst.pos < c.pos by omega, show ¬ dst.pos ≥ c.limit by omega,
        show dst.pos ≠ c.pos by omega, show ¬ mid.pos ≤ c.pos by omega,
        show ¬ dst.pos < mid.pos by omega, ih he n enough]

theorem locate_iff (v : Version) (s : Size) (origin : Cursor) (target : Nat) (l : Located) :
    locate v s target origin.remaining origin = .ok l ↔ l.Spec v s origin target := by
  refine ⟨locate_sound v s target _ origin l, ?_⟩
  rintro ⟨path, rfl, he⟩
  exact locate_complete path l.list l.rest he _ (Nat.le_refl _)

end Silmaril.Proofs.Dwarf.Location.ByteLists
