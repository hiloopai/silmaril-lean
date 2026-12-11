module

import Silmaril.Semantics.Domain.Parameterized.Iteration.Thms

/-! # Client checks using only public headers -/

namespace Silmaril.Proofs.Semantics.Domain.Parameterized.Checks

open Silmaril.Semantics.Domain.Parameterized
open Silmaril.Semantics.Domain.Parameterized.Iteration

-- Assemble rule simulations and close the recursion only once.
example {P Q D E I : Type*} [Preorder P] [Preorder Q] [CompleteLattice D] [CompleteLattice E]
    {F : I → P × D →o D} {G : I → Q × E →o E} {k : P →o Q} {h : D →o E} {u : E → D}
    (s : ∀ i, LaxSquare (F i) (G i) (k.prodMap h) h) (gc : GaloisConnection h u) :
    LaxSquare (lfp (⨆ i, F i)) (lfp (⨆ i, G i)) k h :=
  (LaxSquare.iSup s gc).map_lfp_le gc

-- A constant true translation commutes with self-recursion but loses leastness.
private def loop : Prop × Prop →o Prop := OrderHom.snd
private def always : Prop →o Prop := OrderHom.const Prop True

example : always.comp loop = loop.comp (OrderHom.id.prodMap always) := rfl

example : ¬ LaxSquare (lfp loop) (lfp loop) OrderHom.id always := by
  intro s
  exact lfp_le loop (p := False) (d := False) le_rfl (s False trivial)

-- Rules for two predicates. The second rule uses a fact supplied by the first.
private def seed : Prop × (Prop × Prop) →o Prop × Prop :=
  OrderHom.fst.prod (OrderHom.const _ False)

private def copy : Prop × (Prop × Prop) →o Prop × Prop :=
  (OrderHom.const _ False).prod (OrderHom.fst.comp OrderHom.snd)

example : lfp (seed ⊔ copy) ≠ lfp seed ⊔ lfp copy := by
  intro eq
  have rules := (lfp_unfold (seed ⊔ copy) True).le
  have derived : (lfp (seed ⊔ copy) True).2 := rules.2 (.inr (rules.1 (.inl trivial)))
  rw [eq] at derived
  rcases derived with h | h
  · exact (lfp_le seed (p := True) (d := (True, False)) le_rfl).2 h
  · exact (lfp_le copy (p := True) (d := (False, False)) le_rfl).2 h

/-- Subtract two until returning at zero or looping at one. -/
private def peel (r : ℕ) : ℕ → Part (ℕ ⊕ ℕ)
  | 0 => Part.some (.inl r)
  | 1 => Part.some (.inr 1)
  | n + 2 => Part.some (.inr n)

private theorem peel_step (r n : ℕ) :
    fix partBody (peel r) (n + 2) = fix partBody (peel r) n :=
  (congrFun (fix_unfold partBody (peel r)).symm (n + 2)).trans (Part.bind_some _ _)

private theorem peel_one (r : ℕ) : fix partBody (peel r) 1 = Part.none := by
  rw [fix_partBody_eq_iter, Part.eq_none_iff]
  intro y hy
  refine Elgot.Part.iter_induction (peel r) (fun n _ => n ≠ 1) ?_ ?_ hy rfl
  · rintro _ _ hr rfl
    simp [peel] at hr
  · rintro _ _ _ ht hn rfl
    exact hn (by simpa [peel] using ht)

private theorem peel_even (r n : ℕ) : fix partBody (peel r) (2 * n) = Part.some r := by
  induction n with
  | zero => exact (congrFun (fix_unfold partBody (peel r)).symm 0).trans (Part.bind_some _ _)
  | succ n ih => rw [Nat.mul_succ, peel_step, ih]

private theorem peel_odd (r n : ℕ) : fix partBody (peel r) (2 * n + 1) = Part.none := by
  induction n with
  | zero => exact peel_one r
  | succ n ih => exact (peel_step r (2 * n + 1)).trans ih

-- The corresponding inductive relation has exactly one answer on even
-- inputs and none on odd inputs, including the self-loop.
example (r n y : ℕ) : y ∈ lfp relBody (results (peel r)) (2 * n) ↔ y = r := by
  rw [← results_fix_partBody, mem_results, peel_even, Part.mem_some_iff]

example (r n y : ℕ) : y ∉ lfp relBody (results (peel r)) (2 * n + 1) := by
  rw [← results_fix_partBody, mem_results, peel_odd]
  exact Part.notMem_none y

end Silmaril.Proofs.Semantics.Domain.Parameterized.Checks
