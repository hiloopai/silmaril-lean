module

public import Silmaril.Dwarf.Line.Header
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Line.Matrix

public section

namespace Silmaril.Proofs.Dwarf.Line
open Silmaril.Dwarf Silmaril.Dwarf.Line Silmaril.Dwarf.Line.Fields

theorem field_progress {c mid : Wire.Cursor} {b : Nat} (h : Wire.Field .little 1 c b mid) :
    mid.remaining < c.remaining := by
  obtain ⟨_, ⟨_, _, _, _, limit, pos⟩, _⟩ := h
  have bound := mid.bounded.1
  unfold Wire.Cursor.remaining
  omega

theorem path_sound (n : Nat) (c rest : Wire.Cursor) (acc xs : Path)
    (h : pathLoop n acc c = .ok (xs, rest)) :
    ∃ tail, PathField c tail rest ∧ acc.reverse ++ tail = xs := by
  induction n generalizing c acc with
  | zero => contradiction
  | succ n ih =>
    rw [pathLoop, ok_bind] at h
    obtain ⟨⟨b, mid⟩, byte, next⟩ := h
    have field := (Wire.uint_iff _ _ _ _ _).mp byte
    dsimp at next
    by_cases hz : b = 0
    · subst b
      simp at next
      cases Except.ok.inj next
      exact ⟨[], .endName field, by simp⟩
    · simp [hz] at next
      obtain ⟨tail, spec, eq⟩ := ih _ _ next
      exact ⟨_, .more field hz spec, by simpa [List.append_assoc] using eq⟩

theorem path_complete {c rest : Wire.Cursor} {xs : Path} (spec : PathField c xs rest)
    (n : Nat) (enough : c.remaining ≤ n) (acc : Path) :
    pathLoop n acc c = .ok (acc.reverse ++ xs, rest) := by
  induction spec generalizing acc n with
  | endName h =>
    have progress := field_progress h
    cases n with
    | zero => omega
    | succ _ =>
      rw [pathLoop, ok_bind]
      exact ⟨_, (Wire.uint_iff _ _ _ _ _).mpr h, by simp; rfl⟩
  | @more c mid b tail rest h hz _ ih =>
    have progress := field_progress h
    cases n with
    | zero => omega
    | succ k =>
      rw [pathLoop, ok_bind]
      refine ⟨_, (Wire.uint_iff _ _ _ _ _).mpr h, ?_⟩
      simpa [hz, List.append_assoc] using ih k (by omega) (UInt8.ofNat b :: acc)

theorem path_iff (c rest : Wire.Cursor) (xs : Path) :
    path c = .ok (xs, rest) ↔ PathField c xs rest := by
  constructor
  · intro ok
    obtain ⟨_, spec, rfl⟩ := path_sound _ c rest [] xs ok
    exact spec
  · intro spec
    exact path_complete spec _ (Nat.le_refl _) []

end Silmaril.Proofs.Dwarf.Line
