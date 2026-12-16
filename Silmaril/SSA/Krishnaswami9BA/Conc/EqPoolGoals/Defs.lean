module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ChildStops.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolGoals.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **The goals for the laws of threads and locks** (equations.md 4.12), one for each law. -/
structure PoolThreadLaws9BA (T : ThrModelD16 I) (Es : EffSemD16 I) (𝓔 : CEffAlg9BA T) : Prop where
  /-- `fork-join`: `let a = fork[P, Q] c; join a; r = c ; r`, for a body `c` in which no child of a `fork`
  returns, as in the tree of a region (`CTm.den_childStops`).  Sequencing goes into the child of a
  `fork` of `c`: with a child that returns, the child goes on with `r` on the right and not on the
  left. -/
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqTD16 T (forkTD16 T P Q c fun a => joinTD16 T a r) (Tree.bind c fun _ => r)
  /-- `fork-fork` -/
  forkFork : ∀ {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X),
    PoolEqTD16 T (forkTD16 T P₁ Q₁ c₁ fun a => forkTD16 T P₂ Q₂ c₂ fun b => r a b)
      (forkTD16 T P₂ Q₂ c₂ fun b => forkTD16 T P₁ Q₁ c₁ fun a => r a b)
  /-- `join-join` -/
  joinJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (joinTD16 T a (joinTD16 T b r)) (joinTD16 T b (joinTD16 T a r))
  /-- `detach-past`, for `fork` -/
  detachFork : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z)
    (r : 𝔸 → T.Tr X),
    PoolEqTD16 T (detachTD16 T a (forkTD16 T P Q c r)) (forkTD16 T P Q c fun b => detachTD16 T a (r b))
  /-- `detach-past`, for `join` -/
  detachJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (detachTD16 T a (joinTD16 T b r)) (joinTD16 T b (detachTD16 T a r))
  /-- `detach-past`, for `detach` -/
  detachDetach : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (detachTD16 T a (detachTD16 T b r)) (detachTD16 T b (detachTD16 T a r))
  /-- `detach-past`, for `newlock` -/
  detachNewlock : ∀ {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X),
    PoolEqTD16 T (detachTD16 T a (newlockTD16 T R r)) (newlockTD16 T R fun ℓ => detachTD16 T a (r ℓ))
  /-- `detach-past`, for `acquire` -/
  detachAcquire : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (detachTD16 T a (acquireTD16 T ℓ r)) (acquireTD16 T ℓ (detachTD16 T a r))
  /-- `detach-past`, for `release` -/
  detachRelease : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (detachTD16 T a (releaseTD16 T ℓ r)) (releaseTD16 T ℓ (detachTD16 T a r))
  /-- `detach-past`, for `destroy` -/
  detachDestroy : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (detachTD16 T a (destroyTD16 T ℓ r)) (destroyTD16 T ℓ (detachTD16 T a r))
  /-- `newlock-destroy`: `let ℓ = newlock[R]; destroy ℓ; r = r` -/
  newlockDestroy : ∀ {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X),
    PoolEqTD16 T (newlockTD16 T R fun ℓ => destroyTD16 T ℓ r) r
  /-- `acquire-acquire` -/
  acquireAcquire : ∀ {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X),
    PoolEqTD16 T (acquireTD16 T ℓ (acquireTD16 T m r)) (acquireTD16 T m (acquireTD16 T ℓ r))
  /-- `acquire-release₁`, at the whole lock -/
  acquireRelease : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlInD16 T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm9BA T Γ ξ l .reg),
    CValidReg9BA L (.acquire v (.release v r))
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F) →
    CValidReg9BA L r (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F) →
    PoolEqAt9BA (.acquire v (.release v r)) r
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F)
  /-- `fork-first`, for a child that is local and always ends: it is typed in the total mode at
  `(obs(n, ∅) ∗ P) ∧ Φ`, for a pure `Φ` that the precondition of the equation entails -/
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ Φ : CAssnD16 T Γ}
      {A : S.Ty}
    (P Q : FmlInD16 T Γ) {c : CTm9BA T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm9BA T Γ ξ (.arr A) .reg) (r : CTm9BA T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    (CJudg9BA.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es →
    CValidReg9BA L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    CValidReg9BA L (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAt9BA (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`, for a region `d` that is local and always ends -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ}
      {A : S.Ty}
    (P Q : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg) {d : CTm9BA T Γ ξ (.arr A) .reg}
    {Ld : LTyRD16 T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm9BA T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → (CJudg9BA.reg .tot Ld d F εd).Valid Es →
    CValidReg9BA L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    CValidReg9BA L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAt9BA (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

end Ref

end SSA
