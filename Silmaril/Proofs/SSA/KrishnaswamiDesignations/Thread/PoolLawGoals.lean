module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Local.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_poolLaw_newlockDestroy (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqT T (newlockT T R fun ℓ => destroyT T ℓ r) r := fun _ _ _ hs hs' =>
  Pool.EquivSRev.newlock_destroy hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem proof_poolLaw_acquireAcquire {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X) :
    PoolEqT T (acquireT T ℓ (acquireT T m r)) (acquireT T m (acquireT T ℓ r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.acquire_acquire hs hs'

theorem proof_poolLaw_acquireRelease (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAt (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  fun γ q hq D hD hqD => by
    have s1 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D
        ((CTm.acquire v (.release v r)).den γ) q.1 := hv γ q hq D hD hqD
    have s2 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (r.den γ) q.1 :=
      hv' γ q hq D hD hqD
    rw [CTm.den_acquire, CTm.den_release] at s1 ⊢
    obtain ⟨x, f, ⟨o, lk, ho, hlk, hj₁⟩, -, hj⟩ := hq
    have hx : x.1 = cellAt 1 one_pos (le_refl 1) false v.lg R γ := by
      have h := hj₁.1
      rw [ho.1] at h
      exact (join_func h (join_comm (join_emp lk.1))).trans hlk.1
    have hfull : Join f.1 (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 := by
      have h := join_comm hj.1
      rw [hx] at h
      exact h
    have e := Pool.EquivSRev.acquire_release hW1 (Model.mt_equivariant hE) T.sem_smul hfull
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolLaw_joinJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.join_join hs hs'

theorem proof_poolLaw_detachJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .join) (by simp) (by simp) hs hs'

theorem proof_poolLaw_detachDetach {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .detach) (by simp) (by simp) hs hs'

theorem proof_poolLaw_detachNewlock {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .newlock) (by simp) (by simp) hs hs'

theorem proof_poolLaw_detachAcquire {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .acquire) (by simp) (by simp) hs hs'

theorem proof_poolLaw_detachRelease {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .release) (by simp) (by simp) hs hs'

theorem proof_poolLaw_detachDestroy {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .destroy) (by simp) (by simp) hs hs'

theorem proof_poolLaw_detachFork {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_fork hs hs'

theorem proof_poolLaw_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  fun D p _ hs hs' => by
    have key : forkT T P Q c (fun a => joinT T a r) =
        Tree.node (⟨.inr .fork, (P, Q)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fjK (fun e : PEmpty => e.elim) c r) :=
      congrArg (Tree.node _) (congrArg (Sum.elim _) (funext fun _ =>
        congrArg (Tree.bind c) (funext fun _ => Tree.thrOp_bind _ _ _)))
    have hs₁ : Pool.SafeRetRev I.Mt T.sem D (Tree.node (⟨.inr .fork, (P, Q)⟩ :
        (thrSigF 𝔸 T.Fml I.sig).Act) (Pool.fjK (fun e : PEmpty => e.elim) c r)) p := key ▸ hs
    have h := Pool.EquivSRev.fork_join hW1 (Model.mt_equivariant hE) T.sem_smul hc hs₁ hs'
    exact (congrArg (fun x => Pool.EquivRev I.Mt T.sem D x (Tree.bind c fun _ => r) p) key).mpr h

theorem proof_poolLaw_forkFork (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z₁ Z₂ : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁)
    (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  fun _ _ _ hs hs' =>
    Pool.EquivSRev.fork_fork hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem proof_poolLaw_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAt (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    have e1 : (CTm.fork P Q c
        (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)).den γ =
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.ffK (fun e : PEmpty => e.elim) (c.den γ) (d.den γ) fun x => r.den (γ, x)) := by
      rw [CTm.den_fork]
      refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_))
        (funext fun _ => congrArg (Tree.bind (c.den γ))
          (funext fun _ => Tree.thrOp_bind _ _ _)))
      rw [den_seq, CTm.den_wk]
      refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
      erw [CTm.den_join, CTm.den_ren, Interpretation.renEnv_lift, Interpretation.renEnv_wk]
      have hx : I.val (Tm.lg (c := (ξ.c (A := .base T.tid)).c (A := A)) (.var (.s .z)))
          (((γ, T.tidN.of a), x) : I.env (A :: .base T.tid :: Γ)) = T.tidN.of a := by
        simp only [Tm.lg, Tm.ren, Interpretation.val]
        rfl
      rw [hx, T.tidN.nm_of]
    have e2 : (CTm.slet (.lam (CTm.wk (.slet (.lam r) d))) c).den γ =
        Tree.bind (c.den γ) fun _ => Tree.bind (d.den γ) fun x => r.den (γ, x) := by
      rw [den_seq]
      refine congrArg (Tree.bind (c.den γ)) (funext fun u => ?_)
      rw [CTm.den_wk, den_seq]
    rw [e1] at s1 ⊢
    rw [e2] at s2 ⊢
    have htot : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
        ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
          (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
          I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O := fun pc pp hpc hj => by
      have hmem : ((pc, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
          (((obsA T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
        ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hpc, rfl⟩,
          join_comm (join_emp pc), Obs.join_none_right _⟩, hΦ γ q _ (hent γ hq)⟩
      have hpcD : supp pc ⊆ D := by
        refine subset_trans ?_ hqD
        rw [part_W1 hW1 pc pp q.1 hj]
        exact Finset.subset_union_left
      exact ⟨_, _, _, _, _, hct.1 γ _ hmem D hD hpcD Q.lv ∅ (Or.inr rfl)⟩
    have e := Pool.EquivSRev.fork_first hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (CTm.den_childStops d γ)
      (CTm.den_local_reg hL hW1 c hc γ) htot (safeD_univ s1) (safeD_univ s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolLaw_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).Valid Es)
    (hv : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAt (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    have e1 : (CTm.fork P Q c (.slet (.lam r) d.wk)).den γ =
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fpK (Tree.bind (c.den γ) fun _ => Tree.stopT) (d.den γ)
            fun a x => r.den ((γ, T.tidN.of a), x)) := by
      rw [CTm.den_fork]
      refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
      rw [den_seq, CTm.den_wk]
    have e2 : (CTm.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d).den γ =
        Tree.bind (d.den γ) fun x =>
          Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
            (Pool.fpR (Tree.bind (c.den γ) fun _ => Tree.stopT)
              (fun a x => r.den ((γ, T.tidN.of a), x)) x) := by
      rw [den_seq]
      refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
      rw [CTm.den_fork, CTm.den_wk]
      refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
      rw [CTm.den_ren, Interpretation.renEnv_swap]
    rw [e1] at s1 ⊢
    rw [e2] at s2 ⊢
    obtain ⟨h, f, hh, hf, hj⟩ := hq
    have hPr := ((safeD_univ s1).unfold.fork (P.at γ) (Q.at γ) _ rfl).1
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
    have e := Pool.EquivSRev.fork_past hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (CTm.den_local_reg hL hW1 d hd γ) htot
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨e.1.shows, e.2.shows⟩

theorem proof_poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLaws T Es 𝓔 where
  forkJoin P Q c r hc := proof_poolLaw_forkJoin hE hW1 P Q c r hc
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := proof_poolLaw_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := proof_poolLaw_joinJoin a b r
  detachFork a P Q c r := proof_poolLaw_detachFork a P Q c r
  detachJoin a b r := proof_poolLaw_detachJoin a b r
  detachDetach a b r := proof_poolLaw_detachDetach a b r
  detachNewlock a R r := proof_poolLaw_detachNewlock a R r
  detachAcquire a ℓ r := proof_poolLaw_detachAcquire a ℓ r
  detachRelease a ℓ r := proof_poolLaw_detachRelease a ℓ r
  detachDestroy a ℓ r := proof_poolLaw_detachDestroy a ℓ r
  newlockDestroy R r := proof_poolLaw_newlockDestroy hE hW1 R r
  acquireAcquire ℓ m r := proof_poolLaw_acquireAcquire ℓ m r
  acquireRelease R v r hv hv' := proof_poolLaw_acquireRelease hE hW1 R v r hv hv'
  forkFirst := proof_poolLaw_forkFirst hE hI hW1 hL
  forkPast := proof_poolLaw_forkPast hE hI hW1 hL

end Ref

end SSA.Designated
