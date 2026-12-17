module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-!
Branch validity for the designated state-preserving choice.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Machine.Sched

variable (𝒮 : M.Sched)

theorem RunChoice.validRuns_choice (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : ValidRuns M sem Q Sp D c p) (h' : ValidRuns M sem Q Sp D c' p) :
    ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p := by
  have hs := 𝒮.supports_thrF_bind (𝒮.funSupports_pick h.sup h'.sup)
  rw [𝒮.thrF_op_bind] at hs ⊢
  refine ValidRuns.base hW hM hE hI hsem (fun _ _ sub => hQ sub) (fun _ _ sub => hSp sub) hs
    fun g w hj => ⟨?_, fun B b w' hst _ => ?_⟩
  · show M.step 𝒮.ch w ≠ none
    rw [𝒮.step_eq]
    exact Option.some_ne_none _
  · obtain ⟨O, hO, hmem, hsub, -⟩ := hst
    obtain ⟨rfl, rfl, hb⟩ := 𝒮.mem_inv hO hmem hsub
    refine ⟨p.1, hj, ?_⟩
    have hD : D ⊆ D ∪ supp w' ∪ supp (b, w') :=
      Finset.subset_union_left.trans Finset.subset_union_left
    rcases hb with rfl | rfl
    · rw [𝒮.pick_l]
      exact h.mono hD
    · rw [𝒮.pick_r]
      exact h'.mono hD

theorem RunChoice.validRuns_of_choice
    (h : ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p) :
    ValidRuns M sem Q Sp D c p ∧ ValidRuns M sem Q Sp D c' p := by
  rw [𝒮.thrF_op_bind] at h
  have branch (b : S.R 𝒮.ch) (hb : b = 𝒮.l ∨ b = 𝒮.r) :
      ValidRuns M sem Q Sp D (𝒮.pick c c' b) p := by
    have hs := Tree.supports_node_sub h.sup b
    change Supports (↑(D ∪ supp b) : Set 𝔸) (𝒮.pick c c' b) at hs
    rw [𝒮.supp_res, Finset.union_empty] at hs
    refine ⟨hs, ?_⟩
    intro E _ D₁ q t T o hD hk ho ⟨z, hf⟩ D' σ' q' hr
    let a : (thrSigF 𝔸 Fml S).Act := ⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩
    let root : Tree (thrSigF 𝔸 Fml S).R X := Tree.node a (𝒮.pick c c')
    let σ := Cfg.one T t root p o
    have hF : FitsAt sem σ (E.part q) z := fitsAt_one_iff.1 hf
    have ht : σ.pool.val t = some (root, p) := FMap.val_single_self ..
    obtain ⟨e, he, hj⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    rw [Cfg.part_thr_of ht] at hj
    have ha : M.ActStep 𝒮.ch z.1 ∅ b z.1 := by
      refine ⟨_, 𝒮.step_eq _, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hst := Pool.Step.base (sem := sem) ht he hj ha hj.1
    have hsZ := (hk.known (h.sup.mono (Finset.coe_subset.2 hD))).supp_whole hF
    have heq : D₁ ∪ (supp z.1 ∪ supp (b, z.1)) ∪ supp z.1 = D₁ := by
      rw [supp_prod, 𝒮.supp_res, Finset.empty_union,
        Finset.union_self, Finset.union_eq_left.2 hsZ, Finset.union_eq_left.2 hsZ]
    have step : (sys M sem E).step (D₁, σ, q)
        (D₁, Cfg.one T t (𝒮.pick c c' b) p o, q) := by
      have st := EStep.mk (D := D₁) hF hst (Finset.disjoint_empty_left _)
      rw [heq, Cfg.one_setThr'] at st
      exact st
    exact h.runs E D₁ q t T o hD hk ho ⟨z, hF⟩ D' σ' q' (hr.head (.inl step))
  have l := branch 𝒮.l (Or.inl rfl)
  have r := branch 𝒮.r (Or.inr rfl)
  rw [𝒮.pick_l] at l
  rw [𝒮.pick_r] at r
  exact ⟨l, r⟩

end Machine.Sched
end SSA
