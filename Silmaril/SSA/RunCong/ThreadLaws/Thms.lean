module

public import Silmaril.SSA.RunCong.ThreadLaws.Defs
public import Silmaril.SSA.RunCong.ThreadLaws.Trees.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms
import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Regions

/-!
Individual SC thread laws and the assembled interface on runs.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- Use a tree law at every admitted region entry with the given return post. -/
theorem poolEqAt_of_runs {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P)
    (h : ∀ γ, PoolEqTRuns T (s.den γ) (s'.den γ)) : PoolEqAtR s s' P :=
  RunLaw.poolEqAt_of_runs hv hv' h

theorem poolLaw_newlockDestroy_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqTRuns T (newlockT T R fun ℓ => destroyT T ℓ r) r :=
  RunLaw.poolLaw_newlockDestroy_runs hE hW1 R r

theorem poolLaw_acquireRelease_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : (scRuns T).ValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : (scRuns T).ValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAtR (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  RunLaw.poolLaw_acquireRelease_runs hE hW1 R v r hv hv'

theorem poolLaw_joinJoin_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  RunLaw.poolLaw_joinJoin_runs hE hW1 a b r

theorem poolLaw_detachJoin_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  RunLaw.poolLaw_detachJoin_runs hE hW1 a b r

theorem poolLaw_detachDetach_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  RunLaw.poolLaw_detachDetach_runs hE hW1 a b r

theorem poolLaw_detachNewlock_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqTRuns T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  RunLaw.poolLaw_detachNewlock_runs hE hW1 a R r

theorem poolLaw_detachAcquire_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  RunLaw.poolLaw_detachAcquire_runs hE hW1 a ℓ r

theorem poolLaw_detachRelease_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  RunLaw.poolLaw_detachRelease_runs hE hW1 a ℓ r

theorem poolLaw_detachDestroy_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  RunLaw.poolLaw_detachDestroy_runs hE hW1 a ℓ r

theorem poolLaw_detachFork_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqTRuns T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  RunLaw.poolLaw_detachFork_runs hE hW1 a P Q c r

theorem poolLaw_forkJoin_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  RunLaw.poolLaw_forkJoin_runs hE hW1 P Q c r hc

theorem poolLaw_forkFork_runs (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z₁ Z₂ : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁)
    (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqTRuns T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  RunLaw.poolLaw_forkFork_runs hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r

theorem poolLaw_forkFirst_runs (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtR (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  RunLaw.poolLaw_forkFirst_runs hE hI hW1 hL hnb P Q d r hc hΦ hent hct hv hv'

theorem poolLaw_forkPast_runs (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).Valid Es)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtR (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  RunLaw.poolLaw_forkPast_runs hE hI hW1 hL hnb P Q c r hd hdt hv hv'

theorem poolThreadLaws_runs (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLawsRuns T Es 𝓔 :=
  RunLaw.poolThreadLaws_runs hE hI hW1 hL hnb Es 𝓔

end Ref

end SSA.Designated
