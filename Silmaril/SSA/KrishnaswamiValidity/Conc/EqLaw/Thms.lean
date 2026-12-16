module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Judg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/EqLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The laws.  `CLaw 𝓔 Ax Ty b L r r' P`: the equation `Γ | k : L ⊢ r = r' : P` is an instance of a
law, given the typings in `Ty`; of a law of threads and locks only if `b`.  A side condition on an
annotation (functional) is asked at the environments at which the precondition of the
equation holds of some state (equations.md 4.1). -/
inductive Graded.CLaw (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (Ty : Graded.CJudg T 𝓔 → Prop) : Bool → {Γ : Ctx S} →
    {ξ : Comp Γ} →
    {l : S.LTy} → LTyRD16 T.parts Γ l → CTm9BA T Γ ξ l .reg → CTm9BA T Γ ξ l .reg → CAssnD16 T Γ → Prop
  /-- `ax`, and the rules that are conditions on the model (4.7) -/
  | ax {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
      {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ} : Ax L r r' P → Graded.CLaw 𝓔 Ax Ty b L r r' P
  /-- `observe` -/
  | observe {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : AssnD16 I (A :: Γ)} {R : CAssnD16 T Γ} (e : Tm S .pure Γ A) (r : CTm9BA T (A :: Γ) ξ.g l .reg) :
      (∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional) →
      R.Entails ((liftAD16 T (P.subst e)).star .top) →
      Graded.CLaw 𝓔 Ax Ty b L (.observe A P r) (r.gsubst₁ e) R
  /-- `observe-discard`: an `observe` whose witness is not used.  No side condition: the typing of
  the left side, which the rule `law` asks, has what the law needs. -/
  | observeDiscard {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      (P : AssnD16 I (A :: Γ)) {R : CAssnD16 T Γ} (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty b L (.observe A P r.wkG) r R
  /-- `discard`: a read-only region that always ends, whose result is not used.  The exit of `c` has
  the effect `1`: `ε₀` is the effect of `c` alone. -/
  | discard {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T Γ}
      {Q : CAssnD16 T (A :: Γ)} {c : CTm9BA T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm9BA T Γ ξ l .reg) :
      Ty (.reg .tot (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      Graded.CLaw 𝓔 Ax Ty b L (.slet (.lam r.wk) c) r P
  /-- `duplicate`: a read-only region run twice -/
  | duplicate {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T Γ} {Q : CAssnD16 T (A :: Γ)} {c : CTm9BA T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
      (r : CTm9BA T (A :: A :: Γ) ξ.c.c l .reg) :
      Ty (.reg .part (.arr A Q Fx.one) c P ε₀) → 𝓔.pred .ro ε₀ →
      Graded.CLaw 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c.wk)) c)
        (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro`: two read-only regions in either order -/
  | commuteRo {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ} {Q₁ : CAssnD16 T (A :: Γ)} {Q₂ : CAssnD16 T (B :: Γ)}
      {c₁ : CTm9BA T Γ ξ (.arr A) .reg} {c₂ : CTm9BA T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ}
      (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg) :
      Ty (.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁) → 𝓔.pred .ro ε₁ →
      Ty (.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂) → 𝓔.pred .ro ε₂ →
      Graded.CLaw 𝓔 Ax Ty b L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
        (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P
  /-- `fork-join`: `let a = fork[P, Q] (k'. c); join a; r = c ; r` -/
  | forkJoin {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (P Q : FmlInD16 T Γ)
      (c : CTm9BA T Γ ξ (.arr .unit) .reg) (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀
  /-- `fork-fork` -/
  | forkFork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (P₁ Q₁ P₂ Q₂ : FmlInD16 T Γ) (c₁ c₂ : CTm9BA T Γ ξ (.arr .unit) .reg)
      (r : CTm9BA T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))) P₀
  /-- `fork-first`: `let a = fork[P, Q] (k'. c); (d ; x. (join a; r)) = c ; (d ; x. r)`, for `c` local that
  always ends: it has the type of the child of the `fork` in the total mode, with a pure `Φ` that
  the precondition of the equation entails (decision 43). -/
  | forkFirst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ Φ : CAssnD16 T Γ}
      {A : S.Ty}
      (P Q : FmlInD16 T Γ) {c : CTm9BA T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
      (d : CTm9BA T Γ ξ (.arr A) .reg) (r : CTm9BA T (A :: Γ) ξ.c l .reg) :
      c.Local → Φ.IsPure → P₀.Entails Φ →
      Ty (.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc) →
      Graded.CLaw 𝓔 Ax Ty true L
        (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
        (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀
  /-- `fork-past`: `let a = fork[P, Q] (k'. c); (d ; x. r) = d ; x. (let a = fork[P, Q] (k'. c); r)`, at `P ∗ F`, for `d`
  local that always ends: it has a type from `F` in the total mode. -/
  | forkPast {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {A : S.Ty}
      (P Q : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg) {d : CTm9BA T Γ ξ (.arr A) .reg}
      {Ld : LTyRD16 T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
      (r : CTm9BA T (A :: .base T.tid :: Γ) ξ.c.c l .reg) :
      d.Local → Ty (.reg .tot Ld d F εd) →
      Graded.CLaw 𝓔 Ax Ty true L (.fork P Q c (.slet (.lam r) d.wk))
        (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F)
  /-- `join-join` -/
  | joinJoin {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.join v (.join w r)) (.join w (.join v r)) P₀
  /-- `detach-past`, for `fork` -/
  | detachFork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure ξ.ctx (.base T.tid)) (P Q : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg)
      (r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀
  /-- `detach-past`, for `join` -/
  | detachJoin {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.join w r)) (.join w (.detach v r)) P₀
  /-- `detach-past`, for `detach` -/
  | detachDetach {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.detach w r)) (.detach w (.detach v r)) P₀
  /-- `detach-past`, for `newlock` -/
  | detachNewlock {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure ξ.ctx (.base T.tid)) (R : FmlInD16 T Γ) (r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg)
      :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀
  /-- `detach-past`, for `acquire` -/
  | detachAcquire {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
      (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀
  /-- `detach-past`, for `release` -/
  | detachRelease {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
      (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.release w r)) (.release w (.detach v r)) P₀
  /-- `detach-past`, for `destroy` -/
  | detachDestroy {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v : Tm S .pure ξ.ctx (.base T.tid)) (w : Tm S .pure ξ.ctx (.base T.lck))
      (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀
  /-- `newlock-destroy` -/
  | newlockDestroy {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (R : FmlInD16 T Γ) (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.newlock R (.destroy (.var .z) r.wk)) r P₀
  /-- `acquire-release₁`, at the whole lock -/
  | acquireRelease {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ}
      {m : WithTop ℕ} {O : Finset ℕ} (R : FmlInD16 T Γ) (v : Tm S .pure ξ.ctx (.base T.lck))
      (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.acquire v (.release v r)) r
        (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F)
  /-- `acquire-acquire` -/
  | acquireAcquire {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ : CAssnD16 T Γ}
      (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) :
      Graded.CLaw 𝓔 Ax Ty true L (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀

/-- A law with more typings given. -/
theorem Graded.CLaw.mono {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {Ty Ty' : Graded.CJudg T 𝓔 → Prop}
    (hT : ∀ j, Ty j → Ty' j) {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : Graded.CLaw 𝓔 Ax Ty b L r r' P) :
    Graded.CLaw 𝓔 Ax Ty' b L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.Graded.CLaw <;> first | assumption | exact hT _ ‹_›)

/-- A law that is not a law of threads is a law. -/
theorem Graded.CLaw.thr {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {Ty : Graded.CJudg T 𝓔 → Prop} {Γ : Ctx S} {ξ : Comp Γ}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : Graded.CLaw 𝓔 Ax Ty false L r r' P) : Graded.CLaw 𝓔 Ax Ty true L r r' P := by
  cases h <;> (rule_by_tag SSA.Ref.Graded.CLaw <;> assumption)

end Ref

end SSA
