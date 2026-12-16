module

public import Silmaril.Dwarf.Location.ByteLists.Grammar.Defs
import Silmaril.Proofs.Dwarf.Location.ByteLists.Entries
import Silmaril.Proofs.Dwarf.Location.ByteLists.Progress

public section

namespace Silmaril.Proofs.Dwarf.Location.ByteLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.ByteLists
open Wire (Cursor)

private theorem scan_sound (v : Version) (s : Size) (fuel : Nat) (acc : List Change)
    (c r : Cursor) (ls : RawList) (h : scan v s fuel acc c = .ok (ls, r)) :
    ∃ rows, Encoded v s c ⟨rows, ls.fallback⟩ r ∧ ls.rows = acc.reverse ++ rows := by
  induction fuel generalizing c acc with
  | zero => cases h
  | succ n ih =>
    rw [scan, seq_ok] at h
    obtain ⟨row, m, hr, h⟩ := h
    have first := (record_iff ..).mp hr
    cases row with
    | stop =>
      cases h
      exact ⟨[], .stop first, by simp⟩
    | defaultLoc block =>
      dsimp only at h
      rw [seq_ok] at h
      obtain ⟨row, k, hk, h⟩ := h
      cases row <;> cases h
      exact ⟨[], .defaultLoc first ((record_iff ..).mp hk), by simp⟩
    | change item =>
      obtain ⟨rows, tail, eq⟩ := ih _ _ h
      exact ⟨item :: rows, .more first tail, by simpa [List.append_assoc] using eq⟩

private theorem scan_complete (v : Version) (s : Size) (c r : Cursor) (ls : RawList)
    (h : Encoded v s c ls r) (fuel : Nat) (acc : List Change) (enough : c.remaining ≤ fuel) :
    scan v s fuel acc c = .ok (⟨acc.reverse ++ ls.rows, ls.fallback⟩, r) := by
  induction h generalizing fuel acc with
  | @stop c r last =>
    have := record_moves _ _ _ _ _ last
    have := r.bounded
    cases fuel with
    | zero => unfold Cursor.remaining at enough; omega
    | succ n =>
      rw [scan, seq_ok]
      exact ⟨_, _, (record_iff ..).mpr last, by simp [pure_ok]⟩
  | @defaultLoc c block mid r first last =>
    have := record_moves _ _ _ _ _ first
    have := mid.bounded
    cases fuel with
    | zero => unfold Cursor.remaining at enough; omega
    | succ n =>
      rw [scan, seq_ok]
      refine ⟨_, _, (record_iff ..).mpr first, ?_⟩
      dsimp only
      rw [seq_ok]
      exact ⟨_, _, (record_iff ..).mpr last, by simp [pure_ok]⟩
  | @more c item m rows fb r first tail ih =>
    have := record_moves _ _ _ _ _ first
    have := m.bounded
    cases fuel with
    | zero => unfold Cursor.remaining at enough; omega
    | succ n =>
      rw [scan, seq_ok]
      refine ⟨_, _, (record_iff ..).mpr first, ?_⟩
      have le : m.remaining ≤ n := by unfold Cursor.remaining at *; omega
      simpa [List.append_assoc] using ih n (item :: acc) le

theorem readList_iff (v : Version) (s : Size) (c r : Cursor) (ls : RawList) :
    readList v s c = .ok (ls, r) ↔ Encoded v s c ls r := by
  constructor
  · intro h
    obtain ⟨rows, enc, eq⟩ := scan_sound v s c.remaining [] c r ls h
    simp only [List.reverse_nil, List.nil_append] at eq
    subst rows
    exact enc
  · intro h
    exact scan_complete v s c r ls h c.remaining [] (Nat.le_refl _)

end Silmaril.Proofs.Dwarf.Location.ByteLists
