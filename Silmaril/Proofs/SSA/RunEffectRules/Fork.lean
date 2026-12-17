module

public import Silmaril.SSA.RunEffectRules.Fork.Defs
public import Silmaril.SSA.RunEffects.Structural.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms

/-! Silmaril lift of Neel Krishnaswami's NbR.fork to the syntax of §7.9.
The partition and handle calculations adapt his SC/Conc/ThreadRuns. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

variable {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
  {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
  {δc δ φ : Fx}

/-- The child gives the promised formula at return. Its logical obligation
post may be arbitrary, so this also covers a ranked fork. -/
theorem fork {U : CAssn T (.unit :: Γ)} (stop : StopsNb T)
    (prec : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (deposit : ∀ γ q, q ∈ U.sat γ → q.1 ∈ T.sem (Q.at γ.1))
    (child : Reserved.Reg .part (.arr .unit U φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (parent : Reserved.CEffReg L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    Reserved.CEffReg L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) := by
  intro π tag γ q hq D hD known
  cases Fx.eq_nb_of_nbOnly (Fx.has_both.mp tag).1
  obtain ⟨ct,pt⟩ := Fx.has_both.mp (Fx.has_both.mp tag).2
  have ne : ((P.assn.star F).sat γ).Nonempty := ⟨q,hq⟩
  obtain ⟨u,f,⟨hu,_⟩,hf,j⟩ := hq
  have pc := (supp_left_of_join hw j).trans known
  have pf := (supp_left_of_join hw (join_comm j)).trans known
  have hchild : ∀ a : A,
      Pool.ValidRuns I.Mt T.sem (fun _ => ∅) (fun _ => T.sem (Q.at γ)) (insert a D)
        ((c.den γ).bind fun _ => (Tree.stopT : T.Tr (I.lab l))) u.1 ∧
      Reserved.NbR I.Mt T.sem (fun _ => T.sem (Q.at γ)) (insert a D)
        ((c.den γ).bind fun _ => (Tree.stopT : T.Tr (I.lab l))) u.1 := by
    intro a
    let w : LPart A W T.Fml := (u.1, Obs.obs Q.lv ∅)
    have a0 : w ∈ (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil).sat γ :=
      ⟨⟨(emp, Obs.obs Q.lv ∅), (u.1, Obs.none), ⟨rfl,rfl⟩, ⟨hu,rfl⟩, join_obs u.1 _⟩, ne⟩
    have sub := Finset.subset_insert a D
    have hv := child.1 γ w a0 _ (hD.trans sub) (pc.trans sub)
    have hn := child.2 .nb ct γ w a0 _ (hD.trans sub) (pc.trans sub)
    have v : Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 ∈ T.sem (Q.at γ)}) (fun _ => ∅)
        (insert a D) (c.den γ) u.1 :=
      hv.conseq (fun _ y ⟨O,h⟩ => deposit (γ,y.1) (y.2,w.2.set O) h) (fun _ => subset_rfl)
    refine ⟨?_, stop _ _ _ _ (pc.trans sub) v hn.2⟩
    refine Pool.ValidRuns.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul (sd := ∅) (fun σ _ _ => Tree.smul_stopT σ)
      (Finset.empty_subset _) (v.conseq (fun _ => subset_rfl) (fun _ _ bad => bad.elim)) ?_
    intro K x p _ _ h
    rw [Tree.stopT_eq]
    exact .stop (fun _ _ _ => subset_rfl) (by rw [← Tree.stopT_eq]; exact Tree.supports_stopT _) h
  have hparent : ∀ a p, Join f.1 (hdl W a (Q.at γ)) p →
      Reserved.EffAtR .nb L (insert a D) (r.den (γ,T.tidN.of a)) (p,f.2) := by
    intro a p hp
    have hsub : supp (𝔸 := A) ((γ,T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      exact Finset.union_subset (hD.trans (Finset.subset_insert a D))
        ((T.tidN.supp_of a).trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a D)))
    have hpp : supp (𝔸 := A) p ⊆ insert a D := by
      rw [psupp hw hp, supp_hdl]
      exact Finset.union_subset (pf.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hand : ((hdl W a (Q.at γ), Obs.none) : LPart A W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ,T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      change hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ,T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_z, T.tidN.nm_of]
    have e := parent .nb pt (γ,T.tidN.of a) (p,f.2)
      ⟨_, f, hand, hf, join_none (join_comm hp) f.2⟩ _ hsub hpp
    simpa only [Reserved.EffAtR, Reserved.Exits, LTyR.fx_wk] using e
  have sup := supports_mono hD ((CTm.fork P Q c r).supports_den γ)
  rw [CTm.den_fork] at sup ⊢
  have ex : Reserved.Exits .nb L D ((CTm.fork P Q c r).den γ) q.1 := by
    rw [CTm.den_fork]
    exact Pool.ValidRuns.fold hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (Machine.safeDF_forkRev (R := fun Post Sp D c p => Pool.ValidRuns I.Mt T.sem Post Sp D c p)
        sup (prec γ ne) hu j.1 fun a _ => ⟨(hchild a).1, fun p hp => (hparent a p hp).1⟩)
  rw [CTm.den_fork] at ex
  refine ⟨ex, Pool.NbR.fork hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (ex.conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl)) ?_ ?_⟩
  · intro a _ m n ha hj
    have eq := prec γ ne q.1 m u.1 ha hu ⟨n,join_comm hj⟩ ⟨_,join_comm j.1⟩
    subst m
    exact ⟨(hchild a).1.conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl), (hchild a).2⟩
  · intro a _ m n p ha hj h
    have eq := prec γ ne q.1 m u.1 ha hu ⟨n,join_comm hj⟩ ⟨_,join_comm j.1⟩
    subst m
    have eq' := join_cancel (join_comm hj) (join_comm j.1)
    subst n
    exact ⟨(hparent a p h).1.conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl), (hparent a p h).2⟩

end SSA.RunEffects.Judgment.Proofs
