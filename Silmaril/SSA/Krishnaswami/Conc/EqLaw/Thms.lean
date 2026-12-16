module

public import Silmaril.SSA.Krishnaswami.Conc.Judg.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaTag.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of the concurrent calculus, as schemas (equations.md 4.7, 4.8, 4.10, 4.12)

A law is an axiom whose two sides are not the same tree.  `CLaw 𝓔 Ax Ty b L r r' P` says that
`Γ | k : L ⊢ r = r' : P` is an instance of a law.  The typings of the two sides are not part of it:
the rule `law` of `CDer` (`Conc/Rules.lean`) asks for them.  The index `b` is `true` where the laws of
threads and locks are allowed: each of them is at `true` only, so `CLaw 𝓔 Ax Ty false` has the laws
that an equation "derived without a law of threads" may use.

Some laws have a typing as a premise (`discard`, `duplicate`, `commuteRo`, `forkFirst`, `forkPast`).
The laws are schemas, and are not rules of the one definition of typing and equality, so the
typing judgement is a parameter of them: `Ty j` says that the judgement `j` is given.  The rule `law`
reads it as derivability (`CDer.law'`), and soundness as validity (`EqSem.Sat`).  `CLaw.mono`: a law
with more given.

* `CTm.havoc Q r`: `havoc Q; r`, an exhale of `Q` and then an inhale of `Q`.
* `CTm.Local`: no thread former and no `inhale` (equations.md 4.12).
* `CAx T`: a family of region axioms.  The rules of the heap (`read`, `write-same`, `write-write`,
  `alloc-write`, `alloc-free`, `write-free`; `alloc-new`, `free-exhale`, `read-observe`, `write-havoc`, `havoc-free`),
  `commute`, `commute-havoc`, `havoc-past` and `ax` need a signature or a condition on the model: they
  are instances of `Ax`.
* `CLaw`:
  - 4.8: `observe`, `exhaleWeaken`, `newDiscard`, `inhaleInhale`, `exhaleExhale`, `newCommOp`,
    `newCommInhale`, `newCommExhale`, `newCommObserve`, `newCommNew`, `inhaleExhale`,
    `newInhaleExhale`, `newInhale`, `havocIdem`, `havocAbsorb`;
  - 4.10: `discard`, `duplicate`, `commuteRo`;
  - 4.7: `ax`;
  - 4.12, at `true`: `forkJoin`, `forkFork`, `forkFirst`, `forkPast`, `joinJoin`, the seven cases of
    `detach-past` (`detachFork`, `detachJoin`, `detachDetach`, `detachNewlock`, `detachAcquire`,
    `detachRelease`, `detachDestroy`), `newlockDestroy`, `acquireRelease` (at the whole lock),
    `acquireAcquire`.  `commute-local` is derived from `fork-first`, `fork-past` and `fork-join`.
    In `forkFirst` the child always ends: it has the type of the child of the `fork` in the total
    mode.  In `forkPast`, which is at `P ∗ F`, the region `d` always ends: it has a type from `F` in the
    total mode, so it ends beside `P` and beside the handle.
* `EqSem.Sat E Es 𝓔 Ax b`: (D11), each law holds of the relation at each part of its type: if the
  typings that the law has as premises are valid, with their effects read by `Es`, and the two
  sides are valid, their denotations are equal at each part of the precondition.

Not here: `det` (4.10) and `fix-sim` (4.6), which are held off.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- `havoc Q; r` -/
def CTm.havoc {Γ : Ctx S} {l : S.LTy} (Q : Assn I Γ) (r : CTm T Γ l .reg) : CTm T Γ l .reg :=
  .exhale .unit Q.wk (.inhale .unit Q.wk.wk r.wk.wk)

/-- A term is local: it has no thread former and no `inhale`. -/
def CTm.Local : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Prop
  | _, _, _, .stoup => True
  | _, _, _, .fst t => t.Local
  | _, _, _, .snd t => t.Local
  | _, _, _, .pair t s => t.Local ∧ s.Local
  | _, _, _, .top => True
  | _, _, _, .lam r => r.Local
  | _, _, _, .fix s t => s.Local ∧ t.Local
  | _, _, _, .app t _ => t.Local
  | _, _, _, .let_ _ r => r.Local
  | _, _, _, .op _ _ r => r.Local
  | _, _, _, .letpair _ r => r.Local
  | _, _, _, .case _ r₁ r₂ => r₁.Local ∧ r₂.Local
  | _, _, _, .abort _ => True
  | _, _, _, .slet t u => t.Local ∧ u.Local
  | _, _, _, .inhale _ _ _ => False
  | _, _, _, .exhale _ _ r => r.Local
  | _, _, _, .observe _ _ r => r.Local
  | _, _, _, .new r => r.Local
  | _, _, _, .fork _ _ _ _ => False
  | _, _, _, .join _ _ => False
  | _, _, _, .detach _ _ => False
  | _, _, _, .newlock _ _ => False
  | _, _, _, .acquire _ _ => False
  | _, _, _, .release _ _ => False
  | _, _, _, .destroy _ _ => False

/-- A family of region axioms: `Ax L r r' P` is the axiom `Γ | k : L ⊢ r = r' : P`. -/
abbrev CAx (T : ThrModel I) : Type :=
  {Γ : Ctx S} → {l : S.LTy} → LTyR T.parts Γ l → CTm T Γ l .reg → CTm T Γ l .reg → CAssn T Γ →
    Prop

/-- The laws.  `CLaw 𝓔 Ax Ty b L r r' P`: the equation `Γ | k : L ⊢ r = r' : P` is an instance of a
law, given the typings in `Ty`; of a law of threads and locks only if `b`. -/
inductive CLaw (𝓔 : CEffAlg T) (Ax : CAx T) (Ty : CJudg T 𝓔 → Prop) : Bool → {Γ : Ctx S} →
    {l : S.LTy} → LTyR T.parts Γ l → CTm T Γ l .reg → CTm T Γ l .reg → CAssn T Γ → Prop
  /-- `ax`, and the rules that are conditions on the model (4.7) -/
  | ax {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : Ax L r r' P → CLaw 𝓔 Ax Ty b L r r' P
  /-- `observe` -/
  | observe {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Functional) → R.Entails ((liftA T (P.subst e)).star .top) →
      CLaw 𝓔 Ax Ty b L (.observe A P r) (r.subst₁ e) R
  /-- `exhale-weaken` -/
  | exhaleWeaken {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P P' : Assn I (A :: Γ)} {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) :
      P.Entails P' → (∀ γ, (P'.fam γ).Determinate) →
      CLaw 𝓔 Ax Ty b L (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F)
  /-- `new-discard` -/
  | newDiscard {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      (r : CTm T Γ l .reg) : CLaw 𝓔 Ax Ty b L (.new r.wk) r P
  /-- `inhale-inhale` -/
  | inhaleInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {R : CAssn T Γ}
      (r : CTm T (B :: A :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty b L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
        (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R
  /-- `exhale-exhale` -/
  | exhaleExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {R : CAssn T Γ}
      (r : CTm T (B :: A :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Determinate) → (∀ γ, (Q.fam γ).Determinate) →
      CLaw 𝓔 Ax Ty b L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
        (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R
  /-- `new-commute`, with an action -/
  | newCommOp {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      {v : Tm S .pure Γ (S.esrc f)} {R : CAssn T Γ}
      (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty b L (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `inhale` -/
  | newCommInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty b L (.new (.inhale A (P.ren Ren.wk.lift) r))
        (.inhale A P (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `exhale` -/
  | newCommExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Determinate) →
      CLaw 𝓔 Ax Ty b L (.new (.exhale A (P.ren Ren.wk.lift) r))
        (.exhale A P (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `observe` -/
  | newCommObserve {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Functional) →
      CLaw 𝓔 Ax Ty b L (.new (.observe A (P.ren Ren.wk.lift) r))
        (.observe A P (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `new` -/
  | newCommNew {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : CAssn T Γ}
      (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty b L (.new (.new r)) (.new (.new (r.ren Ren.swap))) R
  /-- `inhale-exhale` -/
  | inhaleExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) :
      P.Avail → (∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
      CLaw 𝓔 Ax Ty b L (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F
  /-- `new-inhale-exhale` -/
  | newInhaleExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) :
      P.AvailNu →
      (∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
      CLaw 𝓔 Ax Ty b L (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F
  /-- `new-inhale` -/
  | newInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      (r : CTm T (.base I.loc :: Γ) l .reg) : Function.Surjective I.ofName →
      CLaw 𝓔 Ax Ty b L (.new r) (.inhale (.base I.loc) Assn.emp r) P
  /-- `havoc-idem` -/
  | havocIdem {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : Assn I Γ}
      {R : CAssn T Γ} (r : CTm T Γ l .reg) :
      (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      CLaw 𝓔 Ax Ty b L (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r) R
  /-- `havoc-absorb` -/
  | havocAbsorb {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q Q' : Assn I Γ}
      {R : CAssn T Γ} (r : CTm T Γ l .reg) :
      Q'.Entails Q → (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      CLaw 𝓔 Ax Ty b L (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R
  /-- `discard`: a read-only region that always ends, whose result is not used.  The exit of `c` has
  the effect `1`: `ε₀` is the effect of `c` alone. -/
  | discard {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ l .reg) :
      Ty (.reg .tot (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      CLaw 𝓔 Ax Ty b L (.slet (.lam r.wk) c) r P
  /-- `duplicate`: a read-only region run twice -/
  | duplicate {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ} {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
      (r : CTm T (A :: A :: Γ) l .reg) :
      Ty (.reg .part (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      CLaw 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c.wk)) c)
        (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro`: two read-only regions in either order -/
  | commuteRo {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ} {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)}
      {c₁ : CTm T Γ (.arr A) .reg} {c₂ : CTm T Γ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ}
      (r : CTm T (B :: A :: Γ) l .reg) :
      Ty (.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁) → 𝓔.pred .ro ε₁ →
      Ty (.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂) → 𝓔.pred .ro ε₂ →
      CLaw 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
        (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P
  /-- `fork-join`: `let a = fork[P, Q] (k'. c); join a; r = c ; r` -/
  | forkJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ} (P Q : FmlIn T Γ)
      (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀
  /-- `fork-fork` -/
  | forkFork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ (.arr .unit) .reg)
      (r : CTm T (.base T.tid :: .base T.tid :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty true L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀
  /-- `fork-first`: `let a = fork[P, Q] (k'. c); (d ; x. (join a; r)) = c ; (d ; x. r)`, for `c` local that
  always ends: it has the type of the child of the `fork` in the total mode. -/
  | forkFirst {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ} {A : S.Ty}
      (P Q : FmlIn T Γ) {c : CTm T Γ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
      (d : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg) :
      c.Local →
      Ty (.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((obsA T Γ Q.lv ∅).star P.assn) εc) →
      CLaw 𝓔 Ax Ty true L
        (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
        (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`: `let a = fork[P, Q] (k'. c); (d ; x. r) = d ; x. (let a = fork[P, Q] (k'. c); r)`, at `P ∗ F`, for `d`
  local that always ends: it has a type from `F` in the total mode. -/
  | forkPast {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
      (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) {d : CTm T Γ (.arr A) .reg}
      {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
      (r : CTm T (A :: .base T.tid :: Γ) l .reg) :
      d.Local → Ty (.reg .tot Ld d F εd) →
      CLaw 𝓔 Ax Ty true L (.fork P Q c (.slet (.lam r) d.wk))
        (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F)
  /-- `join-join` -/
  | joinJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.join v (.join w r)) (.join w (.join v r)) P₀
  /-- `detach-past`, for `fork` -/
  | detachFork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
      (r : CTm T (.base T.tid :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀
  /-- `detach-past`, for `join` -/
  | detachJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.join w r)) (.join w (.detach v r)) P₀
  /-- `detach-past`, for `detach` -/
  | detachDetach {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.detach w r)) (.detach w (.detach v r)) P₀
  /-- `detach-past`, for `newlock` -/
  | detachNewlock {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀
  /-- `detach-past`, for `acquire` -/
  | detachAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀
  /-- `detach-past`, for `release` -/
  | detachRelease {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.release w r)) (.release w (.detach v r)) P₀
  /-- `detach-past`, for `destroy` -/
  | detachDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀
  /-- `newlock-destroy` -/
  | newlockDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (R : FmlIn T Γ) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.newlock R (.destroy (.var .z) r.wk)) r P₀
  /-- `acquire-release₁`, at the whole lock -/
  | acquireRelease {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure Γ (.base T.lck))
      (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.acquire v (.release v r)) r
        (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F)
  /-- `acquire-acquire` -/
  | acquireAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLaw 𝓔 Ax Ty true L (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀

/-- A law with more typings given. -/
theorem CLaw.mono {𝓔 : CEffAlg T} {Ax : CAx T} {Ty Ty' : CJudg T 𝓔 → Prop}
    (hT : ∀ j, Ty j → Ty' j) {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CLaw 𝓔 Ax Ty b L r r' P) :
    CLaw 𝓔 Ax Ty' b L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.CLaw <;> first | assumption | exact hT _ ‹_›)

/-- A law that is not a law of threads is a law. -/
theorem CLaw.thr {𝓔 : CEffAlg T} {Ax : CAx T} {Ty : CJudg T 𝓔 → Prop} {Γ : Ctx S} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax Ty false L r r' P) : CLaw 𝓔 Ax Ty true L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.CLaw <;> assumption)

/-- (D11): each law holds of the relation at each part of its type.  If the typings that an
instance of a law has as premises are valid and its two sides are valid, their denotations are
equal at each part of the precondition. -/
def EqSem.Sat (E : EqSem T) (Es : EffSem I) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ},
    CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
    CEqReg E L r r' P

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem EqSem.Sat.mono {E : EqSem T} {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}
    (h : E.Sat Es 𝓔 Ax true) : E.Sat Es 𝓔 Ax false :=
  fun hl => h hl.thr

end Ref

end SSA
