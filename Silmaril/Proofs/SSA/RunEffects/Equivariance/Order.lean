module

public import Silmaril.Proofs.SSA.RunEffects.Equivariance.Observations
public import Silmaril.Proofs.SSA.RunEffects.Equivariance.Validity

/-!
# Transporting the open run order

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his run order at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

namespace Proofs.Equivariance

variable {D : Finset A} {p : Part A W F} {c b : Tree (thrSigF A F S).R X}
  {Sp : Finset A → Set (Part A W F)}

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include he hs

theorem le (h : LeR M sem Sp D c b p) (π : FinPerm A) :
    LeR M sem (permPost π Sp) (D.map π.toEmbedding) (π • c) (π • b) (π • p) := by
  have test (E : Env A W F X) [MulAction (FinPerm A) E.Q] (U : Finset A) (q : E.Q) (t : A)
      (T : Tbl A W F) (o : Option F) (sub : D.map π.toEmbedding ⊆ U)
      (st : Start E U T t (π • p) o q) (token : StopOk sem (permPost π Sp) o)
      (fit : Fits sem (Cfg.one T t (π • c) (π • p) o) (E.part q)) :
      PoolLeR M sem E U (Cfg.one T t (π • c) (π • p) o) (Cfg.one T t (π • b) (π • p) o) q := by
    have init := start st π⁻¹
    rw [inv_smul_smul] at init
    apply (rename E π⁻¹).pull he hs
    simp only [one, inv_smul_smul]
    exact h.poolLeR_one _ (sub_inv π sub) init (stop_inv hs π token) (fit_inv hs π fit)
  exact ⟨valid he hs h.valid π, valid he hs h.valid' π,
    showsLeS_iff.mpr (fun E _ U q t T o sub st token fit => (test E U q t T o sub st token fit).le),
    fun E _ U q t T o sub st token fit => (test E U q t T o sub st token fit).stuck⟩

theorem le_iff (π : FinPerm A) :
    LeRet M sem (D.map π.toEmbedding) (π • c) (π • b) (π • p) ↔ LeRet M sem D c b p := by
  refine ⟨fun h => ?_, fun h => le he hs h π⟩
  have x := le he hs h π⁻¹
  rwa [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul, inv_smul_smul] at x

end Proofs.Equivariance

end SSA.Pool
