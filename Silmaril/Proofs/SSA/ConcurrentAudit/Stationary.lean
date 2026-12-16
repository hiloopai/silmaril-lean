module

public import Silmaril.SSA.ConcurrentAudit.Frame.Thms
public import Silmaril.SSA.Krishnaswami.Par.Triple.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-! New bridges for Neel Krishnaswami's *ssa-v2*, concurrent model §5.8
and the last step of P9. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {J K : Tree S.R X → W → Prop} {h w : W}
  {c c' : Tree S.R X} {D : Finset A}

theorem stationary_iff (he : M.Equivariant) (hi : M.NoInvent)
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (ag : M.AgreeNom D c c' w) :
    M.out c w = M.out c' w ↔ (M.Faults c w ↔ M.Faults c' w) := by
  rw [out_eq_iff]
  refine ⟨And.left, fun nf => ⟨nf, fun _ => ?_⟩⟩
  exact ⟨fun _ => ⟨ag.exitsTo he, ag.symm.exitsTo he⟩,
    ag.diverges he hi sc, ag.symm.diverges he hi sc'⟩

theorem fixed_agreement (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (hj : M.PersInv J) (hc : J c h) (hk : M.PersInv K) (hc' : K c' h)
    (ag : M.AgreeNom D c c' h) : M.Agree c c' {h} := by
  rintro _ rfl f w j
  obtain ⟨l, r⟩ := agreeNom_iff.mp (ag.mono (Finset.subset_union_left (s₂ := supp f)))
  have ag' := agreeNom_iff.mpr ⟨frame_refinement w1 hj hc l j Finset.subset_union_right,
    frame_refinement w1 hk hc' r j Finset.subset_union_right⟩
  have sub := Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := D) (s₂ := supp f))
  exact (stationary_iff he hi (sc.mono sub) (sc'.mono sub) ag').mpr
    (iff_of_false (hj.not_faults hc j) (hk.not_faults hc' j))

theorem fixed_ro (he : M.Equivariant) (hi : M.NoInvent) (sc : Supports (↑D : Set A) c)
    (ro : M.psiRo X D c h) : M.Ro c {h} := by
  rintro _ rfl f w j
  obtain ⟨nf, ag | ⟨x, ag⟩⟩ := ro f w j
  · refine ⟨nf, .inl ⟨ag.symm.diverges he hi ?_ (M.diverges_bot), fun o ex => ?_⟩⟩
    · exact fun π _ => Tree.smul_bot π
    · obtain ⟨_, _, _, e, -⟩ := ag.exitsTo he ex
      exact M.not_exits_bot e
  · refine ⟨nf, .inr ⟨x, ag.symm.exitsTo he ⟨∅, x, w, .ret _ _, rfl⟩,
      fun div => M.not_diverges_ret (ag.diverges he hi ?_ div), fun o ex => ?_⟩⟩
    · exact sc.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    · obtain ⟨B, y, w', e, rfl⟩ := ag.exitsTo he ex
      obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.mp e
      rfl

private theorem alone (hj : M.PersInv J) {B : Finset A} {x : X} {w' f : W}
    (e : M.Exits c w B x w') :
    ∀ {h}, J c h → Join h f w → ∃ k, Join k f w' ∧ M.Exits c h B x k := by
  induction e with
  | ret => exact fun _ j => ⟨_, j, .ret _ _⟩
  | step st _ ih =>
    intro h hc j
    obtain ⟨k, j', hc'⟩ := hj.frame hc j st
    obtain ⟨k', jf, e⟩ := ih hc' j'
    exact ⟨k', jf, .step (hj.step_alone hc j st j') e⟩

theorem fixed_nb (hi : M.NoInvent) (sc : Supports (↑D : Set A) c)
    (hj : M.PersInv J) (hc : J c h) (nb : M.psiNb X D c h) : M.Nb D c {h} := by
  rintro _ rfl f w j
  obtain ⟨nf, atW⟩ := nb f w j
  refine ⟨nf, ?_, fun B x w' e _ => ?_⟩
  · rcases atW (Env.triv A W) _ PUnit.unit PUnit.unit subset_rfl (Env.triv_named _)
      (Env.triv_supports _ _) (Env.triv_fits _ _) _ _ _ _ (.refl _ _ _ _) with
      ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, r, d⟩
    · exact .inr ⟨_, _, _, _, e.exits_triv.1, rfl⟩
    · exact .inl (r.reaches_triv.diverges (ADiv.diverges_triv d))
  · obtain ⟨k, jf, ek⟩ := alone hj e hc j
    exact ⟨k, jf, ek.supp_subset_union hi sc⟩

open scoped ProdAlg

theorem pool_fixed {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
    (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (eq : Pool.Equiv M sem D (Tree.thrF c) (Tree.thrF c') (h, emp)) :
    M.Agree c c' {h} := by
  rintro k hk f w j
  obtain rfl : k = h := hk
  have sub := Finset.subset_union_left (s₁ := D) (s₂ := supp w)
  have sup := sc.mono (Finset.coe_subset.mpr sub)
  have sup' := sc'.mono (Finset.coe_subset.mpr sub)
  have jf : Join ((k, emp) : Part A W F) (f, emp) (w, emp) := ⟨j, join_emp _⟩
  have eq' := (eq.frame w1 hs jf).mono sub
  have ag := eq'.agreeNom w1 he hi hs sup sup' Finset.subset_union_right
  have safe {t : Tree S.R X} (ht : Pool.SafeRet M sem D (Tree.thrF t) (k, emp)) :
      ¬ M.Faults t w := by
    have nf := SafeD.not_faults_cut he hi ht j
    rw [Tree.cut_thrF] at nf
    exact not_faults_of_bind he (Tree.funSupports_ret_inl (↑D : Set A)) nf
  exact (stationary_iff he hi sup sup' ag).mpr (iff_of_false (safe eq.1.safe) (safe eq.1.safe'))

end SSA.ConcurrentAudit.Proofs
