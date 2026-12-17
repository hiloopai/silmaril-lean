module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsFork.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_poolLawRuns_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  fun D p _ hs hs' => by
    rw [forkT_join] at hs ⊢
    exact SSA.SC.Pool.EquivR.fork_join_runs hW1 (Model.mt_equivariant hE) T.sem_smul hc hs hs'

theorem proof_forkFirst_totT (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} (hΦ : Φ.IsPure)
    (hent : P₀.Entails Φ)
    (hct : CValidRegT (.arr .unit ((SSA.Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((SSA.Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O := fun pc pp hpc hj => by
  have hmem : ((pc, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
      (((SSA.Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
    ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hpc, rfl⟩,
      join_comm (join_emp pc), Obs.join_none_right _⟩, hΦ γ q _ (hent γ hq)⟩
  have hpcD : supp pc ⊆ D := by
    refine subset_trans ?_ hqD
    rw [part_W1 hW1 pc pp q.1 hj]
    exact Finset.subset_union_left
  exact ⟨_, _, _, _, _, hct γ _ hmem D hD hpcD Q.lv ∅ (Or.inr rfl)⟩

theorem proof_poolLawRuns_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : CValidRegT (.arr .unit ((SSA.Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((SSA.Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_forkFirst] at s1 ⊢
    rw [den_firstFork] at s2 ⊢
    exact SSA.SC.Pool.EquivR.fork_first_runs hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (CTm.den_childStops d γ)
      (CTm.den_local_reg hL hW1 c hc γ) (proof_forkFirst_totT hW1 P Q hΦ hent hct hq hD hqD) s1 s2

theorem proof_precise_of_validRuns_fork (hW1 : NomSepAlg.W1 𝔸 W) {X : Type} [Nominal 𝔸 X]
    {P Q : T.Fml} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Q)⟩ → T.Tr X}
    (hst : Pool.HasStart I.sig X T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) p) : Precise T.sem P := by
  obtain ⟨E, _, D₁, q, t, T', o, hD, hK, hF⟩ := hst
  have hSo : Pool.StopOk T.sem (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) o := by
    cases o with
    | none => exact fun _ => rfl
    | some Q' => exact fun _ => Set.empty_subset _
  have hV := hv.valid hW1 hD hK hSo (Pool.fits_one_iff.1 hF)
  exact (Pool.not_thrFault_fork (hV.sound.thread (FMap.val_single_self _ _)).1).1

theorem proof_forkPast_totT (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ}
    {A : S.Ty} (P : FmlIn T Γ) {d : CTm T Γ ξ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)}
    (hdt : CValidRegT Ld d F)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) (hPr : Precise T.sem (P.at γ)) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O := fun pc pp hpc hjp => by
  obtain ⟨h, f, hh, hf, hj⟩ := hq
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
  exact ⟨_, _, _, _, _, hdt γ f hf D hD hfD m O hmO⟩

theorem proof_poolLawRuns_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : CValidRegT Ld d F)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_forkPast] at s1 ⊢
    rw [den_pastFork] at s2 ⊢
    by_cases hst : Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · exact SSA.SC.Pool.EquivR.fork_past_runs hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb)
        (CTm.den_local_reg hL hW1 d hd γ)
        (proof_forkPast_totT hW1 P hdt hq hD hqD (proof_precise_of_validRuns_fork hW1 hst s1)) s1 s2
    · exact ⟨Pool.LeR.of_not_hasStart hst s1.sup s2.sup,
        Pool.LeR.of_not_hasStart hst s2.sup s1.sup⟩

theorem proof_poolForkLawsRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (𝓔 : CEffAlg T) : PoolForkLawsRuns T 𝓔 where
  forkJoin P Q c r hc := proof_poolLawRuns_forkJoin hE hW1 P Q c r hc
  forkFirst P Q := fun d r hc hΦ hent hct hv hv' =>
    proof_poolLawRuns_forkFirst hE hI hW1 hL hnb P Q d r hc hΦ hent hct.1 hv hv'
  forkPast P Q c := fun r hd hdt hv hv' =>
    proof_poolLawRuns_forkPast hE hI hW1 hL hnb P Q c r hd hdt.1 hv hv'

end SSA.V4b3f8f5b.Ref
