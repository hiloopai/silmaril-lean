module

public import Silmaril.SSA.SSAClosurePaths.Effects.Defs

/-! Concatenate the successive segments and locate their boundaries on the same infinite tape. -/

public section

namespace SSA.Closure.Paths.Proofs

open Source

variable {M : Schema} (I : Runtime M) {Γ : Ctx M.sig} {R : M.T}
    (P : Program M Γ R) (γ : I.ctx Γ)

theorem history_cuts {t x es} (h : Segments I P γ t x es) :
    ∃ c : Nat → Nat, c 0 = 0 ∧ ∀ n, c n + 2 ≤ c (n+1) ∧ c (n+1) ≤ c n + budget P ∧
      2*n ≤ c n ∧ c n ≤ n * budget P ∧ history t (c n) = (List.range n).flatMap es := by
  obtain ⟨s, h0, hs⟩ := h
  choose w _ hw lo hi eq using hs
  let u n := (List.range n).flatMap (fun i => w i ++ [none])
  have us n : u (n+1) = u n ++ (w n ++ [none]) := by
    simp [u, List.range_succ]
  have len n : (u (n+1)).length = (u n).length + ((w n).length + 1) := by
    rw [us, List.length_append, List.length_append, List.length_singleton]
  have bounds n : 2*n ≤ (u n).length ∧ (u n).length ≤ n * budget P := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [len, Nat.mul_succ 2 n, Nat.succ_mul n (budget P)]
      exact ⟨Nat.add_le_add ih.1 (lo n), Nat.add_le_add ih.2 (hi n)⟩
  have tape n : t = Stream'.appendStream' (u n) (s n) := by
    induction n with
    | zero => exact h0.symm
    | succ n ih =>
      rw [us, Stream'.append_append_stream, Stream'.append_append_stream, ih, eq n]
      rfl
  have logs n : (u n).filterMap id = (List.range n).flatMap es := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [us, List.filterMap_append, List.filterMap_append, ih, hw]
      simp [List.range_succ]
  refine ⟨fun n => (u n).length, rfl, fun n => ?_⟩
  dsimp only
  rw [len]
  refine ⟨Nat.add_le_add_left (lo n) _, Nat.add_le_add_left (hi n) _, (bounds n).1, (bounds n).2, ?_⟩
  rw [history, tape n, Stream'.take_append_of_le_length (n := (u n).length) (x := u n) (a := s n) (le_refl _),
    List.take_length, logs]

end SSA.Closure.Paths.Proofs
