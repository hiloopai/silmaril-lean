module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ChildStops.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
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
  {I : Model 𝔸 𝒟 W}

section Trees

variable (T : ThrModel I.toInterpretation 𝒩) {X Z : Type}

/-- `fork[P, Q]`, with the child `c`, which stops its thread at its end, and the parent `r a`, for the
id `a` of the child. -/
noncomputable abbrev forkT (P Q : T.Fml) (c : T.Tr Z) (r : 𝔸 → T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .fork, (P, Q)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
    (Sum.elim r fun _ => Tree.bind c fun _ => Tree.stopT)

/-- `join a; r` -/
noncomputable abbrev joinT (a : 𝔸) (r : T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => r

/-- `detach a; r` -/
noncomputable abbrev detachT (a : 𝔸) (r : T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => r

/-- `let ℓ = newlock[R]; r ℓ` -/
noncomputable abbrev newlockT (R : T.Fml) (r : 𝔸 → T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .newlock, R⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) r

/-- `acquire ℓ; r` -/
noncomputable abbrev acquireT (ℓ : 𝔸) (r : T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => r

/-- `release ℓ; r` -/
noncomputable abbrev releaseT (ℓ : 𝔸) (r : T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => r

/-- `destroy ℓ; r` -/
noncomputable abbrev destroyT (ℓ : 𝔸) (r : T.Tr X) : T.Tr X :=
  Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => r

/-- The pools of `c` and `c'` show the same, at each part with which both are safe and do not stop
their thread, knowing the names of the part, or more. -/
def PoolEqT [Nominal 𝔸 X] (c c' : T.Tr X) : Prop :=
  ∀ (D : Finset 𝔸) (p : Part 𝔸 W T.Fml), supp p ⊆ D → Pool.SafeRetRev I.Mt T.sem D c p →
    Pool.SafeRetRev I.Mt T.sem D c' p → Pool.EquivRev I.Mt T.sem D c c' p

end Trees

/-- **The goals for the laws of threads and locks** (equations.md 4.12), one for each law. -/
structure PoolThreadLaws (T : ThrModel I.toInterpretation 𝒩) (Es : EffSem I) (𝓔 : CEffAlg T) :
    Prop where
  /-- `fork-join`: `let a = fork[P, Q] c; join a; r = c ; r`, for a body `c` in which no child of a `fork`
  returns, as in the tree of a region (`CTm.den_childStops`).  Sequencing goes into the child of a
  `fork` of `c`: with a child that returns, the child goes on with `r` on the right and not on the
  left. -/
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqT T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  /-- `fork-fork` -/
  forkFork : ∀ {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X),
    PoolEqT T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b)
  /-- `join-join` -/
  joinJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r))
  /-- `detach-past`, for `fork` -/
  detachFork : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z)
    (r : 𝔸 → T.Tr X),
    PoolEqT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b))
  /-- `detach-past`, for `join` -/
  detachJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r))
  /-- `detach-past`, for `detach` -/
  detachDetach : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r))
  /-- `detach-past`, for `newlock` -/
  detachNewlock : ∀ {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X),
    PoolEqT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ))
  /-- `detach-past`, for `acquire` -/
  detachAcquire : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r))
  /-- `detach-past`, for `release` -/
  detachRelease : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r))
  /-- `detach-past`, for `destroy` -/
  detachDestroy : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r))
  /-- `newlock-destroy`: `let ℓ = newlock[R]; destroy ℓ; r = r` -/
  newlockDestroy : ∀ {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X),
    PoolEqT T (newlockT T R fun ℓ => destroyT T ℓ r) r
  /-- `acquire-acquire` -/
  acquireAcquire : ∀ {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X),
    PoolEqT T (acquireT T ℓ (acquireT T m r)) (acquireT T m (acquireT T ℓ r))
  /-- `acquire-release₁`, at the whole lock -/
  acquireRelease : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg),
    CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    PoolEqAt (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)
  /-- `fork-first`, for a child that is local and always ends: it is typed in the total mode at
  `(obs(n, ∅) ∗ P) ∧ Φ`, for a pure `Φ` that the precondition of the equation entails -/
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
    PoolEqAt (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`, for a region `d` that is local and always ends -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → (CJudg.reg .tot Ld d F εd).Valid Es →
    CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAt (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

end Ref

end SSA.Designated
