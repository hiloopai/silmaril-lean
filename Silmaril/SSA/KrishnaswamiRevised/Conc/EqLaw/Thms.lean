module

public import Silmaril.SSA.Krishnaswami.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The laws.  `CLaw 𝓔 Ax Ty b L r r' P`: the equation `Γ | k : L ⊢ r = r' : P` is an instance of a
law, given the typings in `Ty`; of a law of threads and locks only if `b`. -/
inductive CLawRev (𝓔 : CEffAlgRev T) (Ax : CAx T) (Ty : CJudgRev T 𝓔 → Prop) : Bool → {Γ : Ctx S} →
    {l : S.LTy} → LTyR T.parts Γ l → CTm T Γ l .reg → CTm T Γ l .reg → CAssn T Γ → Prop
  /-- `ax`, and the rules that are conditions on the model (4.7) -/
  | ax {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : Ax L r r' P → CLawRev 𝓔 Ax Ty b L r r' P
  /-- `observe` -/
  | observe {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Functional) → R.Entails ((liftA T (P.subst e)).star .top) →
      CLawRev 𝓔 Ax Ty b L (.observe A P r) (r.subst₁ e) R
  /-- `exhale-weaken` -/
  | exhaleWeaken {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P P' : Assn I (A :: Γ)} {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) :
      P.Entails P' → (∀ γ, (P'.fam γ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F)
  /-- `new-discard` -/
  | newDiscard {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      (r : CTm T Γ l .reg) : CLawRev 𝓔 Ax Ty b L (.new r.wk) r P
  /-- `inhale-inhale` -/
  | inhaleInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {R : CAssn T Γ}
      (r : CTm T (B :: A :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty b L (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
        (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R
  /-- `exhale-exhale` -/
  | exhaleExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : Assn I (A :: Γ)} {Q : Assn I (B :: Γ)} {R : CAssn T Γ}
      (r : CTm T (B :: A :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Determinate) → (∀ γ, (Q.fam γ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
        (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R
  /-- `new-commute`, with an action -/
  | newCommOp {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {f : S.EOp}
      {v : Tm S .pure Γ (S.esrc f)} {R : CAssn T Γ}
      (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty b L (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `inhale` -/
  | newCommInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty b L (.new (.inhale A (P.ren Ren.wk.lift) r))
        (.inhale A P (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `exhale` -/
  | newCommExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (.new (.exhale A (P.ren Ren.wk.lift) r))
        (.exhale A P (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `observe` -/
  | newCommObserve {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
      (∀ γ, (P.fam γ).Functional) →
      CLawRev 𝓔 Ax Ty b L (.new (.observe A (P.ren Ren.wk.lift) r))
        (.observe A P (.new (r.ren Ren.swap))) R
  /-- `new-commute`, with `new` -/
  | newCommNew {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : CAssn T Γ}
      (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty b L (.new (.new r)) (.new (.new (r.ren Ren.swap))) R
  /-- `inhale-exhale` -/
  | inhaleExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) :
      P.Avail → (∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F
  /-- `new-inhale-exhale` -/
  | newInhaleExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) :
      P.AvailNu →
      (∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F
  /-- `new-inhale` -/
  | newInhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
      (r : CTm T (.base I.loc :: Γ) l .reg) : Function.Surjective I.ofName →
      CLawRev 𝓔 Ax Ty b L (.new r) (.inhale (.base I.loc) Assn.emp r) P
  /-- `havoc-idem` -/
  | havocIdem {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q : Assn I Γ}
      {R : CAssn T Γ} (r : CTm T Γ l .reg) :
      (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r) R
  /-- `havoc-absorb` -/
  | havocAbsorb {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {Q Q' : Assn I Γ}
      {R : CAssn T Γ} (r : CTm T Γ l .reg) :
      Q'.Entails Q → (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) →
      CLawRev 𝓔 Ax Ty b L (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R
  /-- `discard`: a read-only region that always ends, whose result is not used.  The exit of `c` has
  the effect `1`: `ε₀` is the effect of `c` alone. -/
  | discard {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
      {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ l .reg) :
      Ty (.reg .tot (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      CLawRev 𝓔 Ax Ty b L (.slet (.lam r.wk) c) r P
  /-- `duplicate`: a read-only region run twice -/
  | duplicate {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ} {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
      (r : CTm T (A :: A :: Γ) l .reg) :
      Ty (.reg .part (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      CLawRev 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c.wk)) c)
        (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro`: two read-only regions in either order -/
  | commuteRo {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ} {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)}
      {c₁ : CTm T Γ (.arr A) .reg} {c₂ : CTm T Γ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ}
      (r : CTm T (B :: A :: Γ) l .reg) :
      Ty (.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁) → 𝓔.pred .ro ε₁ →
      Ty (.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂) → 𝓔.pred .ro ε₂ →
      CLawRev 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
        (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P
  /-- `fork-join`: `let a = fork[P, Q] (k'. c); join a; r = c ; r` -/
  | forkJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ} (P Q : FmlIn T Γ)
      (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀
  /-- `fork-fork` -/
  | forkFork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ (.arr .unit) .reg)
      (r : CTm T (.base T.tid :: .base T.tid :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty true L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀
  /-- `fork-first`: `let a = fork[P, Q] (k'. c); (d ; x. (join a; r)) = c ; (d ; x. r)`, for `c` local that
  always ends: it has the type of the child of the `fork` in the total mode. -/
  | forkFirst {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ} {A : S.Ty}
      (P Q : FmlIn T Γ) {c : CTm T Γ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
      (d : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg) :
      c.Local →
      Ty (.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        ((obsA T Γ Q.lv ∅).star P.assn) εc) →
      CLawRev 𝓔 Ax Ty true L
        (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
        (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`: `let a = fork[P, Q] (k'. c); (d ; x. r) = d ; x. (let a = fork[P, Q] (k'. c); r)`, at `P ∗ F`, for `d`
  local that always ends: it has a type from `F` in the total mode. -/
  | forkPast {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
      (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) {d : CTm T Γ (.arr A) .reg}
      {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
      (r : CTm T (A :: .base T.tid :: Γ) l .reg) :
      d.Local → Ty (.reg .tot Ld d F εd) →
      CLawRev 𝓔 Ax Ty true L (.fork P Q c (.slet (.lam r) d.wk))
        (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F)
  /-- `join-join` -/
  | joinJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.join v (.join w r)) (.join w (.join v r)) P₀
  /-- `detach-past`, for `fork` -/
  | detachFork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
      (r : CTm T (.base T.tid :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀
  /-- `detach-past`, for `join` -/
  | detachJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.join w r)) (.join w (.detach v r)) P₀
  /-- `detach-past`, for `detach` -/
  | detachDetach {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.detach w r)) (.detach w (.detach v r)) P₀
  /-- `detach-past`, for `newlock` -/
  | detachNewlock {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀
  /-- `detach-past`, for `acquire` -/
  | detachAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀
  /-- `detach-past`, for `release` -/
  | detachRelease {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.release w r)) (.release w (.detach v r)) P₀
  /-- `detach-past`, for `destroy` -/
  | detachDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀
  /-- `newlock-destroy` -/
  | newlockDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (R : FmlIn T Γ) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.newlock R (.destroy (.var .z) r.wk)) r P₀
  /-- `acquire-release₁`, at the whole lock -/
  | acquireRelease {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure Γ (.base T.lck))
      (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.acquire v (.release v r)) r
        (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F)
  /-- `acquire-acquire` -/
  | acquireAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      CLawRev 𝓔 Ax Ty true L (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀

/-- A law with more typings given. -/
theorem CLawRev.mono {𝓔 : CEffAlgRev T} {Ax : CAx T} {Ty Ty' : CJudgRev T 𝓔 → Prop}
    (hT : ∀ j, Ty j → Ty' j) {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : CLawRev 𝓔 Ax Ty b L r r' P) :
    CLawRev 𝓔 Ax Ty' b L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.CLawRev <;> first | assumption | exact hT _ ‹_›)

/-- A law that is not a law of threads is a law. -/
theorem CLawRev.thr {𝓔 : CEffAlgRev T} {Ax : CAx T} {Ty : CJudgRev T 𝓔 → Prop} {Γ : Ctx S} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLawRev 𝓔 Ax Ty false L r r' P) : CLawRev 𝓔 Ax Ty true L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.CLawRev <;> assumption)

/-- (D11): each law holds of the relation at each part of its type.  If the typings that an
instance of a law has as premises are valid and its two sides are valid, their denotations are
equal at each part of the precondition. -/
def EqSemRev.Sat (E : EqSemRev T) (Es : EffSem I) (𝓔 : CEffAlgRev T) (Ax : CAx T) (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ},
    CLawRev 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegRev L r P → CValidRegRev L r' P →
    CEqRegRev E L r r' P

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem EqSemRev.Sat.mono {E : EqSemRev T} {Es : EffSem I} {𝓔 : CEffAlgRev T} {Ax : CAx T}
    (h : E.Sat Es 𝓔 Ax true) : E.Sat Es 𝓔 Ax false :=
  fun hl => h hl.thr

end Ref

end SSA
