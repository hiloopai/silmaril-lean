module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- Thread and lock equations, with total validity on the order where a law requires it. -/
structure PoolThreadLawsRuns (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) :
    Prop where
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  forkFork : ∀ {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X),
    PoolEqTRuns T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b)
  joinJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (joinT T a (joinT T b r)) (joinT T b (joinT T a r))
  detachFork : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z)
    (r : 𝔸 → T.Tr X),
    PoolEqTRuns T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b))
  detachJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (joinT T b r)) (joinT T b (detachT T a r))
  detachDetach : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (detachT T b r)) (detachT T b (detachT T a r))
  detachNewlock : ∀ {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X),
    PoolEqTRuns T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ))
  detachAcquire : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r))
  detachRelease : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r))
  detachDestroy : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r))
  newlockDestroy : ∀ {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X),
    PoolEqTRuns T (newlockT T R fun ℓ => destroyT T ℓ r) r
  acquireRelease : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg),
    (scRuns T).ValidReg L (.acquire v (.release v r))
      (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    (scRuns T).ValidReg L r (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    PoolEqAtRuns (.acquire v (.release v r)) r
      (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    CJudg.ValidOrder (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc : CJudg T 𝓔) →
    (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → CJudg.ValidOrder (CJudg.reg .tot Ld d F εd : CJudg T 𝓔) →
    (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

/-- The three fork laws supplied to the thread-law assembly. -/
structure PoolForkLawsRuns (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) : Prop where
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    CJudg.ValidOrder (CJudg.reg .tot (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ) εc : CJudg T 𝓔) →
    (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → CJudg.ValidOrder (CJudg.reg .tot Ld d F εd : CJudg T 𝓔) →
    (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

/-- Region-level read-only laws with typing hypotheses on the order. -/
structure PoolRoLawsOrder (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) :
    Prop where
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ ξ l .reg),
    CJudg.ValidOrder (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔) → 𝓔.pred .ro ε₀ →
    (scRuns T).ValidReg L (.slet (.lam r.wk) c) P → (scRuns T).ValidReg L r P →
    PoolEqAtRuns (.slet (.lam r.wk) c) r P
  duplicate : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg),
    CJudg.ValidOrder (CJudg.reg .part (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔) → 𝓔.pred .ro ε₀ →
    (scRuns T).ValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    (scRuns T).ValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAtRuns (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  commuteRo : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg),
    CJudg.ValidOrder (CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁ : CJudg T 𝓔) → 𝓔.pred .ro ε₁ →
    CJudg.ValidOrder (CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂ : CJudg T 𝓔) → 𝓔.pred .ro ε₂ →
    (scRuns T).ValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    (scRuns T).ValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P →
    PoolEqAtRuns (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- A total read-only region at a part with a start refines a return. -/
def RoEndsTot (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {A : S.Ty} {P : CAssn T Γ} {Q : CAssn T (A :: Γ)}
    {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ},
    CJudg.ValidOrder (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔) → 𝓔.pred .ro ε₀ →
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (X : Type) [Nominal 𝔸 X], Pool.HasStart I.sig X T.sem D q.1 →
    ∃ e, Pool.LeRet I.Mt T.sem D (c.den γ) (Tree.ret e) q.1

end SSA.V4b3f8f5b.Ref
