module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.GhostComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- A term is local: it has no thread former. -/
def CTmD16.Local : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → Prop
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
  | _, _, _, .observe _ _ r => r.Local
  | _, _, _, .fork _ _ _ _ => False
  | _, _, _, .join _ _ => False
  | _, _, _, .detach _ _ => False
  | _, _, _, .newlock _ _ => False
  | _, _, _, .acquire _ _ => False
  | _, _, _, .release _ _ => False
  | _, _, _, .destroy _ _ => False

/-- A family of region axioms: `Ax L r r' P` is the axiom `Γ | k : L ⊢ r = r' : P`. -/
abbrev CAxD16 (T : ThrModelD16 I) : Type :=
  {Γ : Ctx S} → {l : S.LTy} → LTyRD16 T.parts Γ l → CTmD16 T Γ l .reg → CTmD16 T Γ l .reg → CAssnD16 T Γ →
    Prop

/-- The laws.  `CLaw 𝓔 Ax Ty b L r r' P`: the equation `Γ | k : L ⊢ r = r' : P` is an instance of a
law, given the typings in `Ty`; of a law of threads and locks only if `b`.  A side condition on an
annotation (functional) is asked at the environments at which the precondition of the
equation holds of some state (equations.md 4.1). -/
inductive CLawD16 (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (Ty : CJudgD16 T 𝓔 → Prop) : Bool → {Γ : Ctx S} →
    {l : S.LTy} → LTyRD16 T.parts Γ l → CTmD16 T Γ l .reg → CTmD16 T Γ l .reg → CAssnD16 T Γ → Prop
  /-- `ax`, and the rules that are conditions on the model (4.7) -/
  | ax {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ} : Ax L r r' P → CLawD16 𝓔 Ax Ty b L r r' P
  /-- `observe` -/
  | observe {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ} (e : Tm S .pure Γ A) (r : CTmD16 T (A :: Γ) l .reg) :
      (∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional) →
      R.Entails ((liftAD16 T (P.subst e)).star .top) →
      CLawD16 𝓔 Ax Ty b L (.observe A P r) (r.subst₁ e) R
  /-- `observe-discard`: an `observe` whose witness is not used.  No side condition: the typing of
  the left side, which the rule `law` asks, has what the law needs. -/
  | observeDiscard {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      (P : AssnD16 I (A :: Γ)) {R : CAssnD16 T Γ} (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty b L (.observe A P r.wk) r R
  /-- `discard`: a read-only region that always ends, whose result is not used.  The exit of `c` has
  the effect `1`: `ε₀` is the effect of `c` alone. -/
  | discard {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
      {Q : CAssnD16 T (A :: Γ)} {c : CTmD16 T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTmD16 T Γ l .reg) :
      Ty (.reg .tot (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      CLawD16 𝓔 Ax Ty b L (.slet (.lam r.wk) c) r P
  /-- `duplicate`: a read-only region run twice -/
  | duplicate {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T Γ} {Q : CAssnD16 T (A :: Γ)} {c : CTmD16 T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
      (r : CTmD16 T (A :: A :: Γ) l .reg) :
      Ty (.reg .part (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      CLawD16 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c.wk)) c)
        (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro`: two read-only regions in either order -/
  | commuteRo {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ} {Q₁ : CAssnD16 T (A :: Γ)} {Q₂ : CAssnD16 T (B :: Γ)}
      {c₁ : CTmD16 T Γ (.arr A) .reg} {c₂ : CTmD16 T Γ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ}
      (r : CTmD16 T (B :: A :: Γ) l .reg) :
      Ty (.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁) → 𝓔.pred .ro ε₁ →
      Ty (.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂) → 𝓔.pred .ro ε₂ →
      CLawD16 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
        (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P
  /-- `fork-join`: `let a = fork[P, Q] (k'. c); join a; r = c ; r` -/
  | forkJoin {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ} (P Q : FmlInD16 T Γ)
      (c : CTmD16 T Γ (.arr .unit) .reg) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀
  /-- `fork-fork` -/
  | forkFork {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (P₁ Q₁ P₂ Q₂ : FmlInD16 T Γ) (c₁ c₂ : CTmD16 T Γ (.arr .unit) .reg)
      (r : CTmD16 T (.base T.tid :: .base T.tid :: Γ) l .reg) :
      CLawD16 𝓔 Ax Ty true L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀
  /-- `fork-first`: `let a = fork[P, Q] (k'. c); (d ; x. (join a; r)) = c ; (d ; x. r)`, for `c` local that
  always ends: it has the type of the child of the `fork` in the total mode, with a pure `Φ` that
  the precondition of the equation entails (decision 43). -/
  | forkFirst {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ Φ : CAssnD16 T Γ} {A : S.Ty}
      (P Q : FmlInD16 T Γ) {c : CTmD16 T Γ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
      (d : CTmD16 T Γ (.arr A) .reg) (r : CTmD16 T (A :: Γ) l .reg) :
      c.Local → Φ.IsPure → P₀.Entails Φ →
      Ty (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc) →
      CLawD16 𝓔 Ax Ty true L
        (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
        (.slet (.lam (CTmD16.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`: `let a = fork[P, Q] (k'. c); (d ; x. r) = d ; x. (let a = fork[P, Q] (k'. c); r)`, at `P ∗ F`, for `d`
  local that always ends: it has a type from `F` in the total mode. -/
  | forkPast {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {A : S.Ty}
      (P Q : FmlInD16 T Γ) (c : CTmD16 T Γ (.arr .unit) .reg) {d : CTmD16 T Γ (.arr A) .reg}
      {Ld : LTyRD16 T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
      (r : CTmD16 T (A :: .base T.tid :: Γ) l .reg) :
      d.Local → Ty (.reg .tot Ld d F εd) →
      CLawD16 𝓔 Ax Ty true L (.fork P Q c (.slet (.lam r) d.wk))
        (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F)
  /-- `join-join` -/
  | joinJoin {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.join v (.join w r)) (.join w (.join v r)) P₀
  /-- `detach-past`, for `fork` -/
  | detachFork {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (P Q : FmlInD16 T Γ) (c : CTmD16 T Γ (.arr .unit) .reg)
      (r : CTmD16 T (.base T.tid :: Γ) l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀
  /-- `detach-past`, for `join` -/
  | detachJoin {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.join w r)) (.join w (.detach v r)) P₀
  /-- `detach-past`, for `detach` -/
  | detachDetach {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.detach w r)) (.detach w (.detach v r)) P₀
  /-- `detach-past`, for `newlock` -/
  | detachNewlock {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (R : FmlInD16 T Γ) (r : CTmD16 T (.base T.lck :: Γ) l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀
  /-- `detach-past`, for `acquire` -/
  | detachAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀
  /-- `detach-past`, for `release` -/
  | detachRelease {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.release w r)) (.release w (.detach v r)) P₀
  /-- `detach-past`, for `destroy` -/
  | detachDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀
  /-- `newlock-destroy` -/
  | newlockDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (R : FmlInD16 T Γ) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.newlock R (.destroy (.var .z) r.wk)) r P₀
  /-- `acquire-release₁`, at the whole lock -/
  | acquireRelease {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ}
      {m : WithTop ℕ} {O : Finset ℕ} (R : FmlInD16 T Γ) (v : Tm S .pure Γ (.base T.lck))
      (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.acquire v (.release v r)) r
        (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F)
  /-- `acquire-acquire` -/
  | acquireAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) :
      CLawD16 𝓔 Ax Ty true L (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀

/-- A law with more typings given. -/
theorem CLawD16.mono {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {Ty Ty' : CJudgD16 T 𝓔 → Prop}
    (hT : ∀ j, Ty j → Ty' j) {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : CLawD16 𝓔 Ax Ty b L r r' P) :
    CLawD16 𝓔 Ax Ty' b L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.CLawD16 <;> first | assumption | exact hT _ ‹_›)

/-- A law that is not a law of threads is a law. -/
theorem CLawD16.thr {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {Ty : CJudgD16 T 𝓔 → Prop} {Γ : Ctx S} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (h : CLawD16 𝓔 Ax Ty false L r r' P) : CLawD16 𝓔 Ax Ty true L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.CLawD16 <;> assumption)

/-- (D11): each law holds of the relation at each part of its type.  If the typings that an
instance of a law has as premises are valid and its two sides are valid, their denotations are
equal at each part of the precondition. -/
def EqSemD16.Sat (E : EqSemD16 T) (Es : EffSemD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ},
    CLawD16 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegD16 L r P → CValidRegD16 L r' P →
    CEqRegD16 E L r r' P

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem EqSemD16.Sat.mono {E : EqSemD16 T} {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
    (h : E.Sat Es 𝓔 Ax true) : E.Sat Es 𝓔 Ax false :=
  fun hl => h hl.thr

end Ref

end SSA
