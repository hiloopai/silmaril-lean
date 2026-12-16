module

public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRGoals.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- The pools of `c` and `c'` are equal on runs, at each part with which both are safe and do not
stop their thread, knowing the names of the part, or more. -/
def PoolEqRT (T : ThrModel I.toInterpretation 𝒩) {X : Type} [Nominal 𝔸 X] (c c' : T.Tr X) : Prop :=
  ∀ (D : Finset 𝔸) (p : Part 𝔸 W T.Fml), supp p ⊆ D → Pool.SafeRetRev I.Mt T.sem D c p →
    Pool.SafeRetRev I.Mt T.sem D c' p → Pool.EquivRet I.Mt T.sem D c c' p

/-- **The goals for the laws of threads and locks, on runs** (equations.md 4.12 without
`acquire-acquire`), one for each law. -/
structure PoolThreadLawsR (T : ThrModel I.toInterpretation 𝒩) (Es : EffSem I) (𝓔 : CEffAlg T) :
    Prop where
  /-- `fork-join`, for a body `c` in which no child of a `fork` returns -/
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqRT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  /-- `fork-fork` -/
  forkFork : ∀ {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X),
    PoolEqRT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b)
  /-- `join-join` -/
  joinJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqRT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r))
  /-- `detach-past`, for `fork` -/
  detachFork : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z)
    (r : 𝔸 → T.Tr X),
    PoolEqRT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b))
  /-- `detach-past`, for `join` -/
  detachJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqRT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r))
  /-- `detach-past`, for `detach` -/
  detachDetach : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqRT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r))
  /-- `detach-past`, for `newlock` -/
  detachNewlock : ∀ {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X),
    PoolEqRT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ))
  /-- `detach-past`, for `acquire` -/
  detachAcquire : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqRT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r))
  /-- `detach-past`, for `release` -/
  detachRelease : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqRT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r))
  /-- `detach-past`, for `destroy` -/
  detachDestroy : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqRT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r))
  /-- `newlock-destroy`: `let ℓ = newlock[R]; destroy ℓ; r = r` -/
  newlockDestroy : ∀ {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X),
    PoolEqRT T (newlockT T R fun ℓ => destroyT T ℓ r) r
  /-- `acquire-release₁`, at the whole lock -/
  acquireRelease : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg),
    CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    PoolEqAtR (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)
  /-- `fork-first`, for a child that is local and always ends -/
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es →
    CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAtR (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`, for a region `d` that is local and always ends -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → (CJudg.reg .tot Ld d F εd).Valid Es →
    CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAtR (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

/-- **The goals for the laws by the effect `ro`, on runs**: `discard`, `duplicate`, `commute-ro`. -/
structure PoolRoLawsR (T : ThrModel I.toInterpretation 𝒩) (Es : EffSem I) (𝓔 : CEffAlg T) :
    Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ ξ l .reg),
    (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam r.wk) c) P → CValidReg L r P →
    PoolEqAtR (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAtR (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).Valid Es → 𝓔.pred .ro ε₁ →
    (CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).Valid Es → 𝓔.pred .ro ε₂ →
    CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P →
    PoolEqAtR (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Two regions whose trees are equal on runs as pools, wherever both are safe, are equal on runs
at each part of a precondition at which both are valid. -/
theorem poolEqAtR_of {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hv : CValidReg L s P) (hv' : CValidReg L s' P)
    (h : ∀ γ, PoolEqRT T (s.den γ) (s'.den γ)) : PoolEqAtR s s' P := fun γ q hq D hD hqD => by
  have e := h γ D q.1 hqD (safeD_univ (hv γ q hq D hD hqD)) (safeD_univ (hv' γ q hq D hD hqD))
  exact ⟨⟨e.1.shows, e.1.stuck⟩, ⟨e.2.shows, e.2.stuck⟩⟩

/-- The two sides are those of an instance of `acquire-acquire`. -/
def IsAcquireAcquire (s s' : CTm T Γ ξ l .reg) : Prop :=
  ∃ (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg),
    s = .acquire v (.acquire w r) ∧ s' = .acquire w (.acquire v r)

end Ref

end SSA.Designated
