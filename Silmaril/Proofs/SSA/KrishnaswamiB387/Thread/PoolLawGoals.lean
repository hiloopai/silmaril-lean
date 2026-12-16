module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiB387.Conc.Local.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem proof_poolLaw_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T}
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ Φ : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) {c : CTmD16 T Γ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTmD16 T Γ (.arr A) .reg) (r : CTmD16 T (A :: Γ) l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudgD16.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidRegD16 L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)) P₀)
    (hv' : CValidRegD16 L (.slet (.lam (CTmD16.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtD16 (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
      (.slet (.lam (CTmD16.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    have e1 : (CTmD16.fork P Q c
        (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)).den γ =
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.ffK (fun e : PEmpty => e.elim) (c.den γ) (d.den γ) fun x => r.den (γ, x)) := by
      rw [CTmD16.den_fork]
      refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_))
        (funext fun _ => congrArg (Tree.bind (c.den γ))
          (funext fun _ => Tree.thrOp_bind _ _ _)))
      rw [den_seqD16, CTmD16.den_wk]
      refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
      rw [CTmD16.den_join, CTmD16.den_ren, ModelD16.renEnv_lift, ModelD16.renEnv_wk]
      have hx : I.val (.var (.s .z)) (((γ, T.tidN.of a), x) : I.env (A :: .base T.tid :: Γ)) =
          T.tidN.of a := by
        simp only [ModelD16.val, ModelD16.var]
      rw [hx, T.tidN.nm_of]
    have e2 : (CTmD16.slet (.lam (CTmD16.wk (.slet (.lam r) d))) c).den γ =
        Tree.bind (c.den γ) fun _ => Tree.bind (d.den γ) fun x => r.den (γ, x) := by
      rw [den_seqD16]
      refine congrArg (Tree.bind (c.den γ)) (funext fun u => ?_)
      rw [CTmD16.den_wk, den_seqD16]
    rw [e1] at s1 ⊢
    rw [e2] at s2 ⊢
    have htot : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
        ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
          (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
          I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O := fun pc pp hpc hj => by
      have hmem : ((pc, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
          (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
        ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hpc, rfl⟩,
          join_comm (join_emp pc), Obs.join_none_right _⟩, hΦ γ q _ (hent γ hq)⟩
      have hpcD : supp pc ⊆ D := by
        refine subset_trans ?_ hqD
        rw [part_W1 hW1 pc pp q.1 hj]
        exact Finset.subset_union_left
      exact ⟨_, _, _, _, _, hct.1 γ _ hmem D hD hpcD Q.lv ∅ (Or.inr rfl)⟩
    have e := Pool.EquivSRev.fork_first hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
      (ModelD16.mt_persAct hL hW1) T.sem_smul (CTmD16.den_childStops d γ)
      (CTmD16.den_local_reg hL hW1 c hc γ) htot (safeD_univD16 s1) (safeD_univD16 s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolLaw_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T}
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) (c : CTmD16 T Γ (.arr .unit) .reg) {d : CTmD16 T Γ (.arr A) .reg}
    {Ld : LTyRD16 T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTmD16 T (A :: .base T.tid :: Γ) l .reg)
    (hd : d.Local) (hdt : (CJudgD16.reg .tot Ld d F εd).Valid Es)
    (hv : CValidRegD16 L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidRegD16 L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d)
      (P.assn.star F)) :
    PoolEqAtD16 (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    have e1 : (CTmD16.fork P Q c (.slet (.lam r) d.wk)).den γ =
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fpK (Tree.bind (c.den γ) fun _ => Tree.stopT) (d.den γ)
            fun a x => r.den ((γ, T.tidN.of a), x)) := by
      rw [CTmD16.den_fork]
      refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
      rw [den_seqD16, CTmD16.den_wk]
    have e2 : (CTmD16.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d).den γ =
        Tree.bind (d.den γ) fun x =>
          Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
            (Pool.fpR (Tree.bind (c.den γ) fun _ => Tree.stopT)
              (fun a x => r.den ((γ, T.tidN.of a), x)) x) := by
      rw [den_seqD16]
      refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
      rw [CTmD16.den_fork, CTmD16.den_wk]
      refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
      rw [CTmD16.den_ren, ModelD16.renEnv_swap]
    rw [e1] at s1 ⊢
    rw [e2] at s2 ⊢
    obtain ⟨h, f, hh, hf, hj⟩ := hq
    have hPr := ((safeD_univD16 s1).unfold.fork (P.at γ) (Q.at γ) _ rfl).1
    have htot : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
        ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
          (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
          I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O := fun pc pp hpc hjp => by
      obtain rfl : pc = h.1 :=
        hPr q.1 pc h.1 hpc hh.1 ⟨pp, join_comm hjp⟩ ⟨f.1, join_comm hj.1⟩
      obtain rfl : pp = f.1 := join_cancel (join_comm hjp) (join_comm hj.1)
      have hfD : supp f.1 ⊆ D := by
        refine subset_trans ?_ hqD
        rw [part_W1 hW1 h.1 f.1 q.1 hj.1]
        exact Finset.subset_union_right
      obtain ⟨m, O, hmO⟩ : ∃ m O, f.2.Allows m O := by
        cases hf2 : f.2 with
        | none => exact ⟨⊤, ∅, Or.inl rfl⟩
        | obs m O => exact ⟨m, O, Or.inr rfl⟩
      exact ⟨_, _, _, _, _, hdt.1 γ f hf D hD hfD m O hmO⟩
    have e := Pool.EquivSRev.fork_past hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
      (ModelD16.mt_persAct hL hW1) T.sem_smul (CTmD16.den_local_reg hL hW1 d hd γ) htot
      (safeD_univD16 s1) (safeD_univD16 s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) (𝓔 : CEffAlgD16 T) :
    PoolThreadLawsD16 T Es 𝓔 where
  forkJoin P Q c r hc := poolLaw_forkJoin hE hW1 P Q c r hc
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := poolLaw_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := poolLaw_joinJoinD16 a b r
  detachFork a P Q c r := poolLaw_detachForkD16 a P Q c r
  detachJoin a b r := poolLaw_detachJoinD16 a b r
  detachDetach a b r := poolLaw_detachDetachD16 a b r
  detachNewlock a R r := poolLaw_detachNewlockD16 a R r
  detachAcquire a ℓ r := poolLaw_detachAcquireD16 a ℓ r
  detachRelease a ℓ r := poolLaw_detachReleaseD16 a ℓ r
  detachDestroy a ℓ r := poolLaw_detachDestroyD16 a ℓ r
  newlockDestroy R r := poolLaw_newlockDestroyD16 hE hW1 R r
  acquireAcquire ℓ m r := poolLaw_acquireAcquireD16 ℓ m r
  acquireRelease R v r hv hv' := poolLaw_acquireReleaseD16 hE hW1 R v r hv hv'
  forkFirst := proof_poolLaw_forkFirst hE hI hW1 hL
  forkPast := proof_poolLaw_forkPast hE hI hW1 hL

end Ref

end SSA
