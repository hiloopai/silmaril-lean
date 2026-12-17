module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRGoals.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- **The goals for the laws of threads and locks, on runs** (equations.md 4.12), one for each
law. -/
structure PoolThreadLaws (T : ThrModel I.toInterpretation 𝒩) (Es : EffSem I) (𝓔 : CEffAlg T) :
    Prop where
  /-- `fork-join`, for a body `c` in which no child of a `fork` returns -/
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → Designated.Ref.PoolEqRT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  /-- `fork-fork` -/
  forkFork : ∀ {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X),
    Designated.Ref.PoolEqRT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b)
  /-- `join-join` -/
  joinJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r))
  /-- `detach-past`, for `fork` -/
  detachFork : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z)
    (r : 𝔸 → T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b))
  /-- `detach-past`, for `join` -/
  detachJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r))
  /-- `detach-past`, for `detach` -/
  detachDetach : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r))
  /-- `detach-past`, for `newlock` -/
  detachNewlock : ∀ {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ))
  /-- `detach-past`, for `acquire` -/
  detachAcquire : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r))
  /-- `detach-past`, for `release` -/
  detachRelease : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r))
  /-- `detach-past`, for `destroy` -/
  detachDestroy : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r))
  /-- `newlock-destroy`: `let ℓ = newlock[R]; destroy ℓ; r = r` -/
  newlockDestroy : ∀ {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X),
    Designated.Ref.PoolEqRT T (newlockT T R fun ℓ => destroyT T ℓ r) r
  /-- `acquire-release₁`, at the whole lock -/
  acquireRelease : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg),
    CValidReg L (.acquire v (.release v r))
      (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    CValidReg L r (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    Designated.SC.PoolEqAtR (.acquire v (.release v r)) r
      (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)
  /-- `fork-first`, for a child that is local and always ends -/
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).ValidSeg Es →
    CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    Designated.SC.PoolEqAtR (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`, for a region `d` that is local and always ends -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → (CJudg.reg .tot Ld d F εd).ValidSeg Es →
    CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    Designated.SC.PoolEqAtR (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

/-- **The goals for the laws by the effect `ro`, on runs**: `discard`, `duplicate`, `commute-ro`. -/
structure PoolRoLaws (T : ThrModel I.toInterpretation 𝒩) (Es : EffSem I) (𝓔 : CEffAlg T) :
    Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ ξ l .reg),
    (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀).ValidSeg Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam r.wk) c) P → CValidReg L r P →
    Designated.SC.PoolEqAtR (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q Fx.one) c P ε₀).ValidSeg Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    Designated.SC.PoolEqAtR (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).ValidSeg Es → 𝓔.pred .ro ε₁ →
    (CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).ValidSeg Es → 𝓔.pred .ro ε₂ →
    CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P →
    Designated.SC.PoolEqAtR (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P

end Ref

end SSA.Vff77e904
