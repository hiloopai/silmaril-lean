module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Defs

/-!
# A recurrent orbit returns with the observer fixed

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F Y : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ ρ : Cfg A S W F Y} {q : E.Q}

namespace Proofs

private theorem often_finset {Z : Type*} (f : Finset Z) (p : Z → ℕ → Prop)
    (ok : ∀ m, ∃ n ≥ m, ∃ z ∈ f, p z n) : ∃ z ∈ f, ∀ m, ∃ n ≥ m, p z n := by
  classical
  by_contra! h
  choose m stop using h
  obtain ⟨n, ge, z, mem, a⟩ := ok (f.attach.sup fun z => m z.val z.property)
  exact stop z mem n ((Finset.le_sup (f := fun z : ↥f => m z.val z.property)
    (Finset.mem_attach f ⟨z, mem⟩)).trans ge) a

omit [MulAction (FinPerm A) E.Q] in
theorem finite_recurrent (h : FiniteInternal M sem E D σ q) : Recurrent M sem E D σ q := by
  intro z K x r step
  obtain ⟨f, cover⟩ := h _ _ _ r
  have walk : ∀ i, (sys M sem E).SReach (K 0, x 0, z) (K i, x i, z) := by
    intro i
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.tail (step i)
  obtain ⟨_, _, hits⟩ := often_finset f (fun y i => ∃ π : FinPerm A, π • x i = y) (by
    intro m
    obtain ⟨π, mem⟩ := cover _ _ (walk m)
    exact ⟨m, le_rfl, _, mem, π, rfl⟩)
  obtain ⟨i, _, π, eq⟩ := hits 0
  refine ⟨i, fun m => ?_⟩
  obtain ⟨j, ge, ν, e⟩ := hits m
  exact ⟨j, ge, π⁻¹ * ν, by rw [mul_smul, e, ← eq, inv_smul_smul]⟩

omit [Infinite A] in
/-- A finite register splits one supported orbit into only finitely
many orbits. The register does not have to support the configurations. -/
theorem repeat_fixing {Z : Type*} [MulAction (FinPerm A) Z] (x : ℕ → Z) (i : ℕ)
    {I : Finset A} (hi : Supports (↑I : Set A) (x i)) (G : Finset A)
    (hits : ∀ m, ∃ j ≥ m, ∃ π : FinPerm A, π • x j = x i) :
    ∃ j, ∀ m, ∃ k ≥ m, ∃ π : FinPerm A, (∀ a ∈ G, π a = a) ∧ π • x k = x j := by
  obtain ⟨f, cover⟩ := PoolTraces.MarkBudget.finite_renamings G I
  obtain ⟨_, _, many⟩ := often_finset f (fun ρ j =>
    ∃ ν : FinPerm A, (∀ a ∈ G, ν a = a) ∧ ν • x j = ρ • x i) (by
    intro m
    obtain ⟨j, ge, π, e⟩ := hits m
    obtain ⟨ρ, mem, ν, fix, same⟩ := cover π⁻¹
    have id := hi (ρ⁻¹ * (ν * π⁻¹)) (by
      intro a ha
      rw [FinPerm.mul_apply, same a ha, FinPerm.inv_apply_self])
    rw [mul_smul, mul_smul, ← e, inv_smul_smul, e] at id
    exact ⟨j, ge, ρ, mem, ν, fix, by rw [← id, smul_inv_smul]⟩)
  obtain ⟨j, _, ρ, fix, eq⟩ := many 0
  refine ⟨j, fun m => ?_⟩
  obtain ⟨k, ge, ν, keep, e⟩ := many m
  refine ⟨k, ge, ρ⁻¹ * ν, ?_, by rw [mul_smul, e, ← eq, inv_smul_smul]⟩
  intro a ha
  rw [FinPerm.mul_apply, keep a ha]
  exact ρ.injective ((FinPerm.apply_inv_self ρ a).trans (fix a ha).symm)

variable {w : List (Letter E)} {more : Tail E}

theorem not_recurrent {v K x} (h : EscapeAt M sem E D σ q w more v K x) :
    ¬ Recurrent M sem E D σ q := by
  rintro recur
  obtain ⟨i, again⟩ := recur _ _ _ h.reach h.step
  obtain ⟨m, gone⟩ := h.leaves i
  obtain ⟨_, ge, π, eq⟩ := again m
  exact gone _ ge π eq

end Proofs
end SSA.Pool.RunLimit
