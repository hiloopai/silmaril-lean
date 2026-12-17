module

public import Silmaril.Proofs.SSA.RunEffects.Equivariance.Simulation
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms

/-!
# Transport of run validity with indexed return and stop posts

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

variable {D U : Finset A} {σ : Cfg A S W F X} {q : E.Q} {t : A} {T : Tbl A W F} {o : Option F}
  {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

omit [DecidableEq A] [Infinite A] in
theorem sub_inv (π : FinPerm A) (sub : D.map π.toEmbedding ⊆ U) : D ⊆ U.map π⁻¹.toEmbedding := by
  have h := (Finset.map_subset_map (f := π⁻¹.toEmbedding)).mpr sub
  rwa [FinPerm.map_map_inv] at h

include hs in
omit [Infinite A] in
theorem stop_inv (π : FinPerm A) (h : StopOk sem (permPost π Sp) o) : StopOk sem Sp (π⁻¹ • o) := by
  have lift {V} {v} (mem : v ∈ Sp V) : π • v ∈ permPost π Sp (V.map π.toEmbedding) := by
    simpa only [permPost, Set.mem_ofPred_eq, inv_smul_smul, FinPerm.map_map_inv] using mem
  cases o with
  | none =>
    intro V
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v mem
    have contra := lift mem
    rwa [h _] at contra
  | some P =>
    intro V v mem
    have hz := hs π⁻¹ P _ (h _ (lift mem))
    rwa [inv_smul_smul] at hz

include hs in
theorem fit_inv (π : FinPerm A) (h : Fits sem (Cfg.one T t (π • c) (π • p) o) (E.part q)) :
    Fits sem (Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o)) ((E.permuted π⁻¹).part (π⁻¹ • q)) := by
  have x := h.smul hs π⁻¹
  rw [one, inv_smul_smul, inv_smul_smul, ← (rename E π⁻¹).part] at x
  exact x

include he hs in
/-- The fault witness and the owner of an outbox entry both rename.
The stop test is on the principal's live node. -/
theorem ok (π : FinPerm A) (h : OkAt M sem Post Sp (π⁻¹ t) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ)) :
    OkAt M sem (permPost π Post) (permPost π Sp) t D σ where
  nofault := by
    rintro ⟨s, a, r, head, fault⟩
    apply h.nofault
    refine ⟨π⁻¹ s, π⁻¹ • a, π⁻¹ • r, FMap.smul_val_of_some π⁻¹ head, ?_⟩
    rw [← Cfg.smul_tok_val]
    exact fault.smul he hs π⁻¹
  out s x r entry := by
    obtain ⟨who, mem⟩ := h.out _ _ _ (FMap.smul_val_of_some π⁻¹ entry)
    exact ⟨π⁻¹.injective who, mem⟩
  stop κ r entry := h.stop _ _ (Cfg.pool_smul_node π⁻¹ entry)

include he hs in
theorem valid (h : ValidRuns M sem Post Sp D c p) (π : FinPerm A) :
    ValidRuns M sem (permPost π Post) (permPost π Sp) (D.map π.toEmbedding) (π • c) (π • p) := by
  refine ⟨supports_map_smul π h.sup, ?_⟩
  intro E act U q t T o sub st token fit V σ q' path
  have init := start st π⁻¹
  rw [inv_smul_smul] at init
  have r := (rename E π⁻¹).path he hs path
  simp only [Rename.state, one, inv_smul_smul] at r
  exact ok he hs π (h.runs _ _ _ _ _ _ (sub_inv π sub) init (stop_inv hs π token) (fit_inv hs π fit) _ _ _ r)

end Proofs.Equivariance

end SSA.Pool
