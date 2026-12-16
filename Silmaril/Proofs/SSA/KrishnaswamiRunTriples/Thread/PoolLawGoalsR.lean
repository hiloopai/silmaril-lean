module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawJoinR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawDetachR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkForkR.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirstR.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPastR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoalsR.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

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

theorem proof_poolLawR_newlockDestroy (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqRT T (newlockT T R fun ℓ => destroyT T ℓ r) r := fun _ _ _ hs hs' =>
  Pool.EquivR.newlock_destroy hW1 (Model.mt_equivariant hE) T.sem_smul (fun _ _ _ => subset_rfl)
    hs hs'

theorem proof_poolLawR_acquireRelease (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAtR (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  fun γ q hq D hD hqD => by
    have s1 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D
        ((CTm.acquire v (.release v r)).den γ) q.1 := hv γ q hq D hD hqD
    have s2 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (r.den γ) q.1 :=
      hv' γ q hq D hD hqD
    rw [CTm.den_acquire, CTm.den_release] at s1 ⊢
    obtain ⟨p₀, hfull⟩ := lock_full R v hq
    have e := Pool.EquivR.acquire_release hW1 (Model.mt_equivariant hE) T.sem_smul
      (fun _ _ _ => subset_rfl) hfull (safeD_univ s1) (safeD_univ s2)
    exact ⟨⟨e.1.shows, e.1.stuck⟩, ⟨e.2.shows, e.2.stuck⟩⟩

theorem proof_poolLawR_joinJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqRT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivR.join_join hW1 (Model.mt_equivariant hE) T.sem_smul
    (fun _ _ _ => subset_rfl) hs hs'

theorem proof_poolLawR_detachJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqRT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_past (k := .join) hW1 (Model.mt_equivariant hE)
    T.sem_smul (fun _ _ _ => subset_rfl) (by simp) (by simp) hs hs'

theorem proof_poolLawR_detachDetach (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqRT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_past (k := .detach) hW1 (Model.mt_equivariant hE)
    T.sem_smul (fun _ _ _ => subset_rfl) (by simp) (by simp) hs hs'

theorem proof_poolLawR_detachNewlock (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqRT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_past (k := .newlock) hW1 (Model.mt_equivariant hE)
    T.sem_smul (fun _ _ _ => subset_rfl) (by simp) (by simp) hs hs'

theorem proof_poolLawR_detachAcquire (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqRT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_past (k := .acquire) hW1 (Model.mt_equivariant hE)
    T.sem_smul (fun _ _ _ => subset_rfl) (by simp) (by simp) hs hs'

theorem proof_poolLawR_detachRelease (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqRT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_past (k := .release) hW1 (Model.mt_equivariant hE)
    T.sem_smul (fun _ _ _ => subset_rfl) (by simp) (by simp) hs hs'

theorem proof_poolLawR_detachDestroy (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqRT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_past (k := .destroy) hW1 (Model.mt_equivariant hE)
    T.sem_smul (fun _ _ _ => subset_rfl) (by simp) (by simp) hs hs'

theorem proof_poolLawR_detachFork (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqRT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  fun _ _ _ hs hs' => Pool.EquivR.detach_fork hW1 (Model.mt_equivariant hE) T.sem_smul
    (fun _ _ _ => subset_rfl) hs hs'

theorem proof_poolLawR_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqRT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  fun D p _ hs hs' => by
    rw [forkT_join] at hs ⊢
    exact Pool.EquivR.fork_join hW1 (Model.mt_equivariant hE) T.sem_smul hc hs hs'

theorem proof_poolLawR_forkFork (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z₁ Z₂ : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁)
    (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqRT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  fun _ _ _ hs hs' =>
    Pool.EquivR.fork_fork hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

theorem proof_poolLawR_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtR (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    rw [den_forkFirst] at s1 ⊢
    rw [den_firstFork] at s2 ⊢
    have e := Pool.EquivR.fork_first hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (CTm.den_childStops d γ)
      (CTm.den_local_reg hL hW1 c hc γ) (forkFirst_tot hW1 P Q hΦ hent hct hq hD hqD)
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨⟨e.1.shows, e.1.stuck⟩, ⟨e.2.shows, e.2.stuck⟩⟩

theorem proof_poolLawR_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).Valid Es)
    (hv : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtR (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := hv γ q hq D hD hqD
    have s2 := hv' γ q hq D hD hqD
    rw [den_forkPast] at s1 ⊢
    rw [den_pastFork] at s2 ⊢
    have hPr := ((safeD_univ s1).unfold.fork (P.at γ) (Q.at γ) _ rfl).1
    have e := Pool.EquivR.fork_past hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb)
      (CTm.den_local_reg hL hW1 d hd γ) (forkPast_tot hW1 P hdt hq hD hqD hPr)
      (safeD_univ s1) (safeD_univ s2)
    exact ⟨⟨e.1.shows, e.1.stuck⟩, ⟨e.2.shows, e.2.stuck⟩⟩

theorem proof_poolThreadLawsR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLawsR T Es 𝓔 where
  forkJoin P Q c r hc := proof_poolLawR_forkJoin hE hW1 P Q c r hc
  forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r := proof_poolLawR_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r
  joinJoin a b r := proof_poolLawR_joinJoin hE hW1 a b r
  detachFork a P Q c r := proof_poolLawR_detachFork hE hW1 a P Q c r
  detachJoin a b r := proof_poolLawR_detachJoin hE hW1 a b r
  detachDetach a b r := proof_poolLawR_detachDetach hE hW1 a b r
  detachNewlock a R r := proof_poolLawR_detachNewlock hE hW1 a R r
  detachAcquire a ℓ r := proof_poolLawR_detachAcquire hE hW1 a ℓ r
  detachRelease a ℓ r := proof_poolLawR_detachRelease hE hW1 a ℓ r
  detachDestroy a ℓ r := proof_poolLawR_detachDestroy hE hW1 a ℓ r
  newlockDestroy R r := proof_poolLawR_newlockDestroy hE hW1 R r
  acquireRelease R v r hv hv' := proof_poolLawR_acquireRelease hE hW1 R v r hv hv'
  forkFirst := proof_poolLawR_forkFirst hE hI hW1 hL hnb
  forkPast := proof_poolLawR_forkPast hE hI hW1 hL hnb

end Ref

end SSA.Designated
