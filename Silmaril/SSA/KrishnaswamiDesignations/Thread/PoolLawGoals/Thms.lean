module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Local.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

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

/-- The field `newlockDestroy` of `PoolThreadLaws`. -/
theorem poolLaw_newlockDestroy (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqT T (newlockT T R fun ℓ => destroyT T ℓ r) r :=
  proof_poolLaw_newlockDestroy hE hW1 R r

/-- The field `acquireAcquire` of `PoolThreadLaws`. -/
theorem poolLaw_acquireAcquire {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X) :
    PoolEqT T (acquireT T ℓ (acquireT T m r)) (acquireT T m (acquireT T ℓ r)) :=
  proof_poolLaw_acquireAcquire ℓ m r

/-- The field `acquireRelease` of `PoolThreadLaws`. -/
theorem poolLaw_acquireRelease (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAt (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  proof_poolLaw_acquireRelease hE hW1 R v r hv hv'

/-- The field `joinJoin` of `PoolThreadLaws`. -/
theorem poolLaw_joinJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  proof_poolLaw_joinJoin a b r

/-- The field `detachJoin` of `PoolThreadLaws`. -/
theorem poolLaw_detachJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  proof_poolLaw_detachJoin a b r

/-- The field `detachDetach` of `PoolThreadLaws`. -/
theorem poolLaw_detachDetach {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  proof_poolLaw_detachDetach a b r

/-- The field `detachNewlock` of `PoolThreadLaws`. -/
theorem poolLaw_detachNewlock {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  proof_poolLaw_detachNewlock a R r

/-- The field `detachAcquire` of `PoolThreadLaws`. -/
theorem poolLaw_detachAcquire {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  proof_poolLaw_detachAcquire a ℓ r

/-- The field `detachRelease` of `PoolThreadLaws`. -/
theorem poolLaw_detachRelease {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  proof_poolLaw_detachRelease a ℓ r

/-- The field `detachDestroy` of `PoolThreadLaws`. -/
theorem poolLaw_detachDestroy {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  proof_poolLaw_detachDestroy a ℓ r

/-- The field `detachFork` of `PoolThreadLaws`. -/
theorem poolLaw_detachFork {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  proof_poolLaw_detachFork a P Q c r

/-- The field `forkJoin` of `PoolThreadLaws`. -/
theorem poolLaw_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  proof_poolLaw_forkJoin hE hW1 P Q c r hc

/-- The field `forkFork` of `PoolThreadLaws`. -/
theorem poolLaw_forkFork (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z₁ Z₂ : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁)
    (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  proof_poolLaw_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r

/-- The field `forkFirst` of `PoolThreadLaws`. -/
theorem poolLaw_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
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
  proof_poolLaw_forkFirst hE hI hW1 hL P Q d r hc hΦ hent hct hv hv'

/-- The field `forkPast` of `PoolThreadLaws`. -/
theorem poolLaw_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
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
  proof_poolLaw_forkPast hE hI hW1 hL P Q c r hd hdt hv hv'

/-- **The goals for the laws of threads and locks hold** (equations.md 4.12), at a model whose
machine is equivariant, invents no name, and has only actions that do not consult the frame, with
(W1). -/
theorem poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (𝓔 : CEffAlg T) :
    PoolThreadLaws T Es 𝓔 :=
  proof_poolThreadLaws hE hI hW1 hL Es 𝓔

end Ref

end SSA.Designated
