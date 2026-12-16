module

public import Silmaril.Dwarf.Location.RangeLists.Grammar.Defs
import Silmaril.Proofs.Dwarf.Location.ByteLists.Entries
import Silmaril.Proofs.Dwarf.Location.RangeLists.Record
import Silmaril.Proofs.Dwarf.Location.RangeLists.Header

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists
open Wire (Cursor)
open ByteLists (seq_ok pure_ok)

private theorem sound (ctx : Context) (fuel : Nat) (b : Option Nat) (acc xs : List Span)
    (c r : Cursor) (h : readSpans.go ctx fuel b acc c = .ok (xs, r)) :
    ∃ tail, Encoded ctx b c tail r ∧ xs = acc.reverse ++ tail := by
  induction fuel generalizing b c acc with
  | zero => cases h
  | succ n ih =>
    rw [readSpans.go, seq_ok] at h
    obtain ⟨entry, m, row, h⟩ := h
    have head := (record_iff ..).mp row
    cases entry with
    | stop => cases h; exact ⟨[], .stop head, by simp⟩
    | defaultLoc => cases h
    | base x =>
      obtain ⟨ys, tail, eq⟩ := ih _ _ _ h
      exact ⟨ys, .base head tail, eq⟩
    | bounded x y =>
      dsimp only at h
      rw [seq_ok] at h
      obtain ⟨span, k, hs, h⟩ := h
      obtain ⟨ok, rfl⟩ := (lift_ok ..).mp hs
      unfold checkedSpan at ok
      split at ok
      · rename_i bounds
        cases ok
        obtain ⟨ys, tail, eq⟩ := ih _ _ _ h
        refine ⟨_, .span head bounds tail, ?_⟩
        by_cases xy : x < y <;> simpa [xy, List.append_assoc] using eq
      · cases ok

private theorem budget {ctx : Context} {b : Option Nat} {c m : Cursor} {row : Entry}
    (head : RecordBytes ctx b c row m) : m.remaining < c.remaining := by
  have := record_moves head
  have := m.bounded
  unfold Cursor.remaining
  omega

private theorem complete {ctx : Context} {b : Option Nat} {c r : Cursor} {rs : List Span}
    (h : Encoded ctx b c rs r) (fuel : Nat) (acc : List Span) (le : c.remaining ≤ fuel) :
    readSpans.go ctx fuel b acc c = .ok (acc.reverse ++ rs, r) := by
  induction h generalizing fuel acc with
  | stop head =>
    have := budget head
    cases fuel with
    | zero => omega
    | succ n =>
      rw [readSpans.go, seq_ok]
      exact ⟨_, _, (record_iff ..).mpr head, by simp [pure_ok]⟩
  | base head _ ih =>
    have := budget head
    cases fuel with
    | zero => omega
    | succ n =>
      rw [readSpans.go, seq_ok]
      exact ⟨_, _, (record_iff ..).mpr head, ih n acc (by omega)⟩
  | @span b c x y mid xs r head bounds _ ih =>
    have := budget head
    cases fuel with
    | zero => omega
    | succ n =>
      rw [readSpans.go, seq_ok]
      refine ⟨_, _, (record_iff ..).mpr head, ?_⟩
      dsimp only
      rw [seq_ok]
      refine ⟨⟨x, y⟩, mid, (lift_ok ..).mpr ⟨by simp [checkedSpan, bounds], rfl⟩, ?_⟩
      have enough : mid.remaining ≤ n := by omega
      by_cases xy : x < y
      · simpa [xy, List.append_assoc] using ih n (⟨x, y⟩ :: acc) enough
      · simpa [xy] using ih n acc enough

theorem readSpans_iff (ctx : Context) (b : Option Nat) (c r : Cursor) (rs : List Span) :
    readSpans ctx b c = .ok (rs, r) ↔ Encoded ctx b c rs r := by
  constructor
  · intro h
    obtain ⟨xs, enc, eq⟩ := sound ctx c.remaining b [] rs c r h
    simpa [eq] using enc
  · intro h
    exact complete h c.remaining [] (Nat.le_refl _)

end Silmaril.Proofs.Dwarf.Location.RangeLists
