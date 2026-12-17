module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRGoals.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawRuns.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 09a15d4ccecb905ab16935211bb858940ddeeda6.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- The trees of two regions are equal on runs, for a thread that does not stop, at each part of
`P`. -/
def _root_.SSA.SC.PoolEqAtRuns {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}
    {l : S.LTy} (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.EquivRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1

open _root_.SSA.SC (PoolEqAtRuns)

/-- The pools of `c` and `c'` are equal on runs, at each part with which both are valid on runs and
do not stop their thread, knowing the names of the part, or more. -/
def _root_.SSA.Ref.PoolEqTRuns (T : ThrModel I.toInterpretation 𝒩) {X : Type} [Nominal 𝔸 X] (c c' : T.Tr X) :
    Prop :=
  ∀ (D : Finset 𝔸) (p : Part 𝔸 W T.Fml), supp p ⊆ D →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D c p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D c' p →
    Pool.EquivRet I.Mt T.sem D c c' p

/-- **The goals for the laws of threads and locks, with their premises on runs** (equations.md
4.12), one for each law.  The typing premise of `fork-first` and of `fork-past` is in the total mode,
with its effect clause on the order. -/
structure _root_.SSA.Ref.PoolThreadLawsRuns (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) :
    Prop where
  /-- `fork-join`, for a body `c` in which no child of a `fork` returns -/
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  /-- `fork-fork` -/
  forkFork : ∀ {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml)
    (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X),
    PoolEqTRuns T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b)
  /-- `join-join` -/
  joinJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (joinT T a (joinT T b r)) (joinT T b (joinT T a r))
  /-- `detach-past`, for `fork` -/
  detachFork : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml) (c : T.Tr Z)
    (r : 𝔸 → T.Tr X),
    PoolEqTRuns T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b))
  /-- `detach-past`, for `join` -/
  detachJoin : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (joinT T b r)) (joinT T b (detachT T a r))
  /-- `detach-past`, for `detach` -/
  detachDetach : ∀ {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (detachT T b r)) (detachT T b (detachT T a r))
  /-- `detach-past`, for `newlock` -/
  detachNewlock : ∀ {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X),
    PoolEqTRuns T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ))
  /-- `detach-past`, for `acquire` -/
  detachAcquire : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r))
  /-- `detach-past`, for `release` -/
  detachRelease : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r))
  /-- `detach-past`, for `destroy` -/
  detachDestroy : ∀ {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X),
    PoolEqTRuns T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r))
  /-- `newlock-destroy`: `let ℓ = newlock[R]; destroy ℓ; r = r` -/
  newlockDestroy : ∀ {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X),
    PoolEqTRuns T (newlockT T R fun ℓ => destroyT T ℓ r) r
  /-- `acquire-release₁`, at the whole lock -/
  acquireRelease : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
    {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
    (r : CTm T Γ ξ l .reg),
    (scRuns T).ValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    (scRuns T).ValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) →
    PoolEqAtRuns (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)
  /-- `fork-first`, for a child that is local and always ends -/
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc : CJudg T 𝓔).ValidOrder →
    (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`, for a region `d` that is local and always ends -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → (CJudg.reg .tot Ld d F εd : CJudg T 𝓔).ValidOrder →
    (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

/-- **The three laws of `fork` that are not proved with their premises on runs**: `fork-join`,
`fork-first`, `fork-past`.  The fields are those of `PoolThreadLawsRuns`. -/
structure _root_.SSA.Ref.PoolForkLawsRuns (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) : Prop where
  /-- `fork-join`, for a body `c` in which no child of a `fork` returns -/
  forkJoin : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X),
    Tree.ChildStops c → PoolEqTRuns T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r)
  /-- `fork-first`, for a child that is local and always ends -/
  forkFirst : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg), c.Local →
    Φ.IsPure → P₀.Entails Φ →
    (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc : CJudg T 𝓔).ValidOrder →
    (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀ →
    (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ →
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`, for a region `d` that is local and always ends -/
  forkPast : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg),
    d.Local → (CJudg.reg .tot Ld d F εd : CJudg T 𝓔).ValidOrder →
    (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F) →
    (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) →
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)

/-- **The goals for the laws by the effect `ro`, with `ro` on the order and the premises on runs**:
`discard`, `duplicate`, `commute-ro`. -/
structure _root_.SSA.Ref.PoolRoLawsOrder (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) :
    Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ ξ l .reg),
    (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔).ValidOrder → 𝓔.pred .ro ε₀ →
    (scRuns T).ValidReg L (.slet (.lam r.wk) c) P → (scRuns T).ValidReg L r P →
    PoolEqAtRuns (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔).ValidOrder → 𝓔.pred .ro ε₀ →
    (scRuns T).ValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    (scRuns T).ValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAtRuns (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁ : CJudg T 𝓔).ValidOrder → 𝓔.pred .ro ε₁ →
    (CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂ : CJudg T 𝓔).ValidOrder → 𝓔.pred .ro ε₂ →
    (scRuns T).ValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    (scRuns T).ValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P →
    PoolEqAtRuns (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P

/-- **The goals for the laws that are not laws of threads and are not by the effect `ro`, with
their premises on runs**: the axioms of the model, `observe`, `observe-discard`.  In stage 1 the
three are by the bridge at a region. -/
structure _root_.SSA.Ref.PoolInnerLawsRuns (T : ThrModel I.toInterpretation 𝒩) (Ax : CAx T) : Prop where
  /-- an axiom of the model -/
  ax : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → (scRuns T).ValidReg L s P → (scRuns T).ValidReg L s' P →
    PoolEqAtRuns s s' P
  /-- `observe` -/
  observe : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ} (e : Tm S .pure Γ A)
    (r : CTm T (A :: Γ) ξ.g l .reg),
    (∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional) →
    R.Entails ((liftA T (P.subst e)).star .top) →
    (scRuns T).ValidReg L (.observe A P r) R → (scRuns T).ValidReg L (r.gsubst₁ e) R →
    PoolEqAtRuns (.observe A P r) (r.gsubst₁ e) R
  /-- `observe-discard` -/
  observeDiscard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ)) {R : CAssn T Γ} (r : CTm T Γ ξ l .reg),
    (scRuns T).ValidReg L (.observe A P r.wkG) R → (scRuns T).ValidReg L r R →
    PoolEqAtRuns (.observe A P r.wkG) r R

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The trees of the two regions are two trees of the model before one continuation, at each part
of `P`, knowing the names of the environment and of the part, or more; the names known support the
two trees and the continuation; and the two trees agree along frames at the state of the part.  It
is `AgreeAt` with the agreement asked with no premise of safety. -/
def _root_.SSA.SC.AgreeAtAll (s s' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      I.Mt.AgreeNom D a a' q.1.1

/-! ## The three laws by `ro`: from trees to regions -/

/-- **The goals for the laws by the effect `ro`, on trees, with `ro` on the order**: the three
theorems `Pool.EquivR.discard_ro_runs`, `duplicate_ro_runs`, `commute_ro_runs` at no part to stop
with, where the tree that is left out, doubled or moved has `RoR` at the part, for `RoSeg` of its
first segment at the state of the part.  For `discard` the tree has the first half of `RoR`: it is
below `ret e` on runs for one `e`.  With `RoR` and "the first segment does not diverge" the law is
false: `newlock R; destroy ℓ; ⊥` is below `⊥` on runs, and its first segment is one node
(refinement.md 4.15). -/
structure _root_.SSA.Ref.PoolRoLawsTrees (T : ThrModel I.toInterpretation 𝒩) : Prop where
  /-- `discard` -/
  discard : ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {c : T.Tr X} {r : T.Tr Y}, supp p ⊆ D → Supports (↑D : Set 𝔸) c →
    (∃ e : X, Pool.LeRet I.Mt T.sem D c (Tree.ret e) p) →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D r p →
    Pool.EquivRet I.Mt T.sem D (Tree.bind c fun _ => r) r p
  /-- `duplicate` -/
  duplicate : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {c : T.Tr X} {r : X → X → T.Tr Z}, supp p ⊆ D → Supports (↑D : Set 𝔸) c →
    FunSupports (↑D : Set 𝔸) (fun z : X × X => r z.1 z.2) → Pool.RoR I.Mt T.sem D c p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun x => r x x) p →
    Pool.EquivRet I.Mt T.sem D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p
  /-- `commute-ro` -/
  commuteRo : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml} {c₁ : T.Tr X} {c₂ : T.Tr Y} {r : X → Y → T.Tr Z}, supp p ⊆ D →
    Supports (↑D : Set 𝔸) c₁ → Supports (↑D : Set 𝔸) c₂ →
    FunSupports (↑D : Set 𝔸) (fun z : X × Y => r z.1 z.2) → Pool.RoR I.Mt T.sem D c₁ p →
    Pool.RoR I.Mt T.sem D c₂ p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p →
    Pool.EquivRet I.Mt T.sem D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p

/-- **A region typed in the total mode at an effect with `ro` ends, on the order**: at each part
of its precondition that has a start, its tree is below `ret e` on runs for one `e`.  The typing
gives `RoR`, either half, and the total triple; this says that the total triple leaves the first
half.  A hypothesis of `poolRoLawsOrder`, for `discard`; not proved. -/
def _root_.SSA.Ref.RoEndsTot (T : ThrModel I.toInterpretation 𝒩) (𝓔 : CEffAlg T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {A : S.Ty} {P : CAssn T Γ} {Q : CAssn T (A :: Γ)}
    {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ},
    (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀ : CJudg T 𝓔).ValidOrder → 𝓔.pred .ro ε₀ →
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (X : Type) [Nominal 𝔸 X], Pool.HasStart I.sig X T.sem D q.1 →
    ∃ e, Pool.LeRet I.Mt T.sem D (c.den γ) (Tree.ret e) q.1

export _root_.SSA.Ref (PoolEqTRuns PoolThreadLawsRuns PoolForkLawsRuns PoolRoLawsOrder
  PoolInnerLawsRuns PoolRoLawsTrees RoEndsTot)

end SSA.Designated.Ref

namespace SSA.Designated.SC
export _root_.SSA.SC (PoolEqAtRuns AgreeAtAll)
end SSA.Designated.SC
