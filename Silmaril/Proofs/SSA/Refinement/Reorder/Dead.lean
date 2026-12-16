module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Step
import Silmaril.Proofs.SSA.Refinement.Reorder.Front

/-! A dead endpoint forces a total local action to occur. Move its first occurrence to the front. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

section Shows

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem advance_dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {K : Finset 𝔸} {τ : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) (K, τ, q'))
    (hd : (sys M sem E).Dead (K, τ, q')) :
    ∃ u' K', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Reach u' (K', τ, q') ∧ (sys M sem E).Dead (K', τ, q') := by
  obtain ⟨σ₁, σ₂, g₁, hsp, hs₂, hs₁, hk₁, hout₂, hdom₂, hside, hK₁, hG₁, hids, hg₁⟩ :=
    adv_start hW hP hsem hK hG hs
  have hJ : JRel sem E (D, σ, q) (D, σ₁, (σ₂, g₁, q)) :=
    JRel.mk hsp hside hG.1 (Finset.Subset.refl _) hids
  obtain ⟨v, path, rel, _, kn, nf⟩ := (NoFault.split_sim hW).reach ⟨hJ, rfl, hK, hG.2⟩ hr
  rcases Sys3.reach_first path with idle | ⟨s₁, s₂, before, step, after⟩
  · have same := (alone_reach_keeps hout₂ idle).1
    have entry := rel.split.1
    rw [same] at entry
    have ht := entry.pool.right hs₂
    obtain ⟨z, fit⟩ := fits_reach hr hG.1
    obtain ⟨e, _, hj⟩ := Cfg.take_thr fit.prod ht
    have waits := ((LocalOutcomes.disabled_iff fit nf.now hd.1).mp hd.2).1 s _ _ ht
    exact (htot e.1 z.1 hj.1 (LocalOutcomes.waits_node.mp waits)).elim
  · obtain ⟨u', u₂, first, prefixRun, matchStep⟩ :=
      advance_first hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁
        hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ before step
    obtain ⟨⟨K', ρ, q''⟩, tailRun, target⟩ := (merge_sim hW hP).reach matchStep after
    have e : ρ = τ := target.split.1.func rel.split.1
    have eq : q'' = q' := target.split.2.symm.trans rel.split.2
    subst ρ
    subst q''
    have rest := prefixRun.trans tailRun
    exact ⟨_, _, first, rest,
      dead_names hW hE hsem (Known.reach hW ((Sys.Reach.step first.step).trans rest) hK) hd⟩

end Shows

end SSA.Refinement.Reorder.Proofs
