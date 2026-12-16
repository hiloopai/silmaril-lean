module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Step

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkPast.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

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

section Run

variable [MulAction (FinPerm 𝔸) E.Q] {a t : 𝔸} {Q : Fml} {px : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem trun_par_up {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      Free M sem E (Dτ, τ, u.2.2) →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        Free M sem E (Dτ₁, τ₁, u.2.2) := by
  induction h with
  | ret y u =>
    intro τ Dτ pp pp' ps _ hM hD hDτ hfit hsa
    rw [Tree.ret_bind, Tree.ret_bind] at hM
    exact ⟨Dτ, τ, pp, pp', ps, hD, hDτ, rfl, Sys.Reach.refl _, hM, hfit, hsa⟩
  | @step D σ q z k₀ v₀ κ p e B b w' h' y u' hF ht he hpe hact hj' hd hrest ih =>
    intro τ Dτ pp pp' ps haf hM hD hDτ hfit hsa
    have hM' : FJThr a t Q ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k)
        ((Tree.node ⟨.inl k₀, v₀⟩ κ).bind k') ca pp pp' px ps σ τ := hM
    have hD' : D ⊆ Dτ := hD
    have hDτ' : Dτ ⊆ insert a D := hDτ
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hM'.thr_s))
    obtain ⟨z', hFτ⟩ : Fits sem τ (E.part q) := hfit
    obtain ⟨z₀, hF₀, ez, -, -⟩ := hM'.fits_down hFτ
    obtain rfl : z₀ = z := hF₀.prod.func hF.prod
    obtain ⟨eτ, heτ, hpeτ⟩ := Cfg.take_thr hFτ.prod hM'.thr_t
    have hpp : pp'.1 = pp.1 := join_func hM'.hd.1 (join_emp pp.1)
    have h1 : Join pp.1 eτ.1 z₀.1 := by rw [ez, ← hpp]; exact hpeτ.1
    obtain ⟨f, hf, hpf⟩ := join_assoc (join_comm hM'.split.1) hpe.1
    obtain rfl : f = eτ.1 := join_cancel (join_comm hpf) (join_comm h1)
    have hBn : B ⊆ u'.1 := by
      obtain ⟨O, -, -, hBs, -⟩ := hact
      refine (hBs.trans ?_).trans hrest.names
      exact Finset.subset_union_right.trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
    have haB : a ∉ B := fun hb => haf (hBn hb)
    have hdτ : Disjoint B (Dτ ∪ supp z'.1) := by
      rw [← ez]
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      rcases Finset.mem_union.1 hx' with h2 | h2
      · rcases Finset.mem_insert.1 (hDτ' h2) with rfl | h3
        · exact haB hx
        · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_left _ h3)
      · exact Finset.disjoint_left.1 hd hx (Finset.mem_union_right _ h2)
    have hact' : M.ActStep ⟨k₀, v₀⟩ z'.1 B b w' := by rw [← ez]; exact hact
    have htt : τ.pool.val t = some (Tree.node ⟨.inl k₀, v₀⟩ (fun b => (κ b).bind k'), pp') := by
      rw [← Tree.bind_node]
      exact hM'.thr_t
    obtain ⟨h₂, hh₂⟩ := (base_ok hsa.now htt eτ.1 z'.1 hpeτ.1).2 B b w' hact'
      (hdτ.mono_right Finset.subset_union_left)
    obtain ⟨ab, hab, hab'⟩ := join_assoc' hh₂ hf
    obtain rfl : ab = h' := join_cancel hab' hj'
    have step1 := Step.base (M := M) (sem := sem) htt heτ hpeτ hact' hh₂
    have e1 := EStep.mk (D := Dτ) hFτ step1 hdτ
    have hM₂ : FJThr a t Q ((κ b).bind k) ((κ b).bind k') ca (h₂, pp.2) (h₂, pp'.2) px
        (ab, p.2) (σ.setThr t ((κ b).bind k) (ab, p.2))
        (τ.setThr t ((κ b).bind k') (h₂, pp'.2)) :=
      ⟨(hM'.fj.setThr_left hM'.ne _ _).setThr_right_t _ _, FMap.val_insert_self _ _ _,
        FMap.val_insert_self _ _ _,
        (FMap.val_insert_of_ne _ hM'.ne _).trans hM'.thr_a,
        ⟨join_comm hab, hM'.split.2⟩, ⟨join_emp h₂, hM'.hd.2⟩, hM'.ne⟩
    obtain ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, eq, hreach, hM₁, hfit₁, hsa₁⟩ := ih haf hM₂
      (show D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1 ⊆
          Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 by
        rw [← ez]
        exact names_step_sub hD')
      (show Dτ ∪ (supp z'.1 ∪ supp (b, w')) ∪ supp z'.1 ⊆
          insert a (D ∪ (supp z₀.1 ∪ supp (b, w')) ∪ supp z₀.1) by
        rw [← ez, ← Finset.insert_union, ← Finset.insert_union]
        exact names_step_sub hDτ')
      (step1.fits ⟨z', hFτ⟩)
      (hsa.reach (Sys.Reach.step e1))
    exact ⟨Dτ₁, τ₁, pp₁, pp₁', ps₁, h3, h4, eq, (Sys.Reach.step e1).trans hreach, hM₁, hfit₁,
      hsa₁⟩

end Run

end SSA.Refinement.Reorder.Proofs
