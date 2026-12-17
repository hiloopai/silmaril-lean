module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawNewlock.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml X} {t : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem nd_sreach_of {D : Finset 𝔸}
    (hn : Precise sem R ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem R ∧ Join pR p₀ p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨z, hF⟩ := hF
  obtain ⟨hP, pR, p₀, hpR, hj⟩ := hn
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ T.lk.dom)
  have hl : T.lk.val ℓ = none :=
    FMap.not_mem_dom_iff.1 fun h => hℓ (Finset.mem_union_right _ h)
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by
    have hc : z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1 :=
      hF.agree.cells ℓ
    rw [hl] at hc
    exact hc)
  have ht : (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X).pool.val t =
      some (newlockN R fun ℓ => destroyN ℓ r, p) := FMap.val_single_self _ _
  obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod ht
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p₁, hj', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  have hstep1 := Step.newlock (M := M) (g := E.part q) ht
    (TAct.newlock (sem := sem) (T := T) ℓ R pR hP hl hpR hj hj')
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_singleton_left.2 fun h =>
    hℓ (Finset.mem_union_left _ h))
  obtain ⟨z₁, hF₁⟩ := hstep1.fits ⟨z, hF⟩
  rw [show (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X) =
    ⟨T, FMap.single t (newlockN R fun ℓ => destroyN ℓ r, p), tokOne t o, FMap.empty, emp⟩ from rfl,
    one_setThr] at hF₁ e1
  have hstep2 := Step.destroy (M := M) (g := E.part q)
    (σ := (⟨T.lkIns ℓ (R, .free pR), FMap.single t (destroyN ℓ r, p₁), tokOne t o, FMap.empty,
      emp⟩ :
      Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _)
    (TAct.destroy (sem := sem) ℓ R pR hj' (FMap.val_insert_self _ _ _) (join_comm hj))
  have e2 := EStep.mk (D := D ∪ {ℓ} ∪ supp z.1) hF₁ hstep2 (Finset.disjoint_empty_left _)
  rw [one_setThr, Tbl.lkDel_lkIns hl] at e2
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e1).tail e2⟩

end LawRuns.SC.Pool.Proofs

end SSA
