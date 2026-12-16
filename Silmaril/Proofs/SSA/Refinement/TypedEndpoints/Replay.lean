module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-!
# Replaying a finite witness at the original observer endpoint

Independent extension of **Neel Krishnaswami**'s `catch_reach` and `DivAt.rename`
to `StuckAt`. See *ssa-v2*, `notes/concurrent/refinement.md` §4.4,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c` and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hI0 : ∀ a w, M.step a w ≠ some ∅)

variable {σ τ : Cfg A S W F X} {K L : Finset A} {q q₁ q₂ : E.Q} {π : FinPerm A}

include hE hsem in
/-- Inverse simulation reflects both kinds of disabledness and absence of bottom. -/
private theorem dead_smul (hn : E.Named D) (fixes : ∀ a ∈ D, π a = a)
    (dead : (sys M sem E).Dead (K, τ, q₂)) :
    (sys M sem E).Dead (K.map π.toEmbedding, π • τ, π • q₂) := by
  have inv : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (fixes a ha)
  apply (sys_smul hE hsem hn inv).dead _ dead
  simp only [stSmul, FinPerm.map_map_inv, inv_smul_smul]

include hE hsem in
theorem rename (hk : Known E D σ q) (fixes : ∀ a ∈ D, π a = a)
    (h : StuckAt M sem E D σ q (π • q₂)) : StuckAt M sem E D σ q q₂ := by
  obtain ⟨K, τ, run, live, dead⟩ := h
  have inv : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (fixes a ha)
  obtain ⟨_, run', rfl⟩ := (sys_smul hE hsem hk.env inv).reach
    (R := fun u v => v = stSmul π⁻¹ u) rfl run
  simp only [stSmul, FinPerm.map_eq_of_fixes inv, hk.pool π⁻¹ inv, hk.state π⁻¹ inv,
    inv_smul_smul] at run'
  refine ⟨_, _, run', ?_, ?_⟩
  · simpa only [Cfg.smul_pool, FMap.smul_dom, ne_eq, Finset.map_eq_empty] using live
  · simpa only [inv_smul_smul] using dead_smul hE hsem hk.env inv dead

include hW hE hsem in
/-- A larger set of forbidden names may force a different endpoint during replay. -/
theorem replay (hn : E.Named D) (sub : D ⊆ K) (src : Known E K τ q₁)
    (fixes : ∀ a ∈ D, π a = a) (dst : Known E L (π • τ) (π • q₁))
    (h : StuckAt M sem E K τ q₁ q₂) :
    ∃ ρ : FinPerm A, (∀ a ∈ D, ρ a = a) ∧ StuckAt M sem E L (π • τ) (π • q₁) (ρ • q₂) := by
  obtain ⟨N, ξ, run, live, dead⟩ := h
  obtain ⟨ρ, N', fixρ, _, _, run'⟩ :=
    catch_reach hW hE hsem hn (Dp := L) sub src fixes run
  refine ⟨ρ, fixρ, N', ρ • ξ, run', ?_, ?_⟩
  · simpa only [Cfg.smul_pool, FMap.smul_dom, ne_eq, Finset.map_eq_empty] using live
  · exact dead_names hW hE hsem (Known.reach hW run' dst) (dead_smul hE hsem hn fixρ dead)

include hW hE hsem in
theorem splice (hk : Known E D σ q) (sub : D ⊆ K) (src : Known E K τ q₁)
    (fixes : ∀ a ∈ D, π a = a)
    (pre : (sys M sem E).Reach (D, σ, q) (L, π • τ, π • q₁))
    (h : StuckAt M sem E K τ q₁ q₂) : StuckAt M sem E D σ q q₂ := by
  obtain ⟨ρ, fixρ, N, ξ, run, live, dead⟩ :=
    replay hW hE hsem hk.env sub src fixes (Known.reach hW pre hk) h
  exact rename hE hsem hk fixρ ⟨N, ξ, pre.trans run, live, dead⟩

end SSA.Refinement.TypedEndpoints.Proofs
