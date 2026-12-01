module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply

/-! # Proofs for a nested sum-of-product reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem fetch_eff : ¬ IsPure (false : Bool) ShOp.fetch := fun h => by cases h
theorem halt_eff : ¬ IsPure (false : Bool) ShOp.halt := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) ShOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := ShOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | fetch => cases hf
  | halt => cases hf
  | keep => cases hf

section Syntax

/-- `x, b, a`: the context of the shape `inl (a, b)`. -/
abbrev cAB : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())
/-- `x, c`: the context of the shape `inr c`. -/
abbrev cC : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

abbrev shAB : Shape replyTy := .inl (.pair (.atom ()) (.atom ()))
abbrev shC : Shape replyTy := .inr (.atom ())

/-- The opening at `inl (a, b)`, with what the two branches keep. -/
abbrev openAB (onTest : Tm Empty ShOp 7) (onRight : Tm Empty ShOp 4) : Tm Empty ShOp 3 :=
  .case (.inl (.pair (.bv 0) (.bv 1)))
    (.let₂ (.bv 0) (.case (.op .look (.bv 0)) (keepT onTest) .unit)) (keepT onRight)

/-- The opening at `inr c`. -/
abbrev openC (onTest : Tm Empty ShOp 6) (onRight : Tm Empty ShOp 3) : Tm Empty ShOp 2 :=
  .case (.inr (.bv 0)) (.let₂ (.bv 0) (.case (.op .look (.bv 0)) (keepT onTest) .unit)) (keepT onRight)

theorem t_AB : shAB.open oneAtom tBody =
    openAB (.inl (.pair (.bv 4) (.bv 5))) (.inl (.pair (.bv 1) (.bv 2))) := by
  simp [Shape.open, tBody, body, Tm.bsubst, Tm.upSub, Shape.symbol, Shape.weaken, Symbol.term,
    Symbol.rename, Tm.lift, Isotope.BoundCtx.Renaming.succ, Isotope.BoundCtx.Renaming.comp]
  rfl

theorem t_C : shC.open oneAtom tBody = openC (.inr (.bv 4)) (.inr (.bv 1)) := by
  simp [Shape.open, tBody, body, Tm.bsubst, Tm.upSub, Shape.symbol, Shape.weaken, Symbol.term,
    Tm.lift, Isotope.BoundCtx.Renaming.succ]
  rfl

theorem rebuilt_AB : shAB.open oneAtom tRebuiltBody =
    openAB (.inl (.pair (.bv 2) (.bv 1))) (.inr (.bv 0)) := by
  simp [Shape.open, tRebuiltBody, body, Tm.bsubst, Tm.upSub, Shape.symbol, Shape.weaken, Symbol.term,
    Symbol.rename, Tm.lift, Isotope.BoundCtx.Renaming.succ, Isotope.BoundCtx.Renaming.comp]
  rfl

theorem rebuilt_C : shC.open oneAtom tRebuiltBody =
    openC (.inl (.pair (.bv 2) (.bv 1))) (.inr (.bv 0)) := by
  simp [Shape.open, tRebuiltBody, body, Tm.bsubst, Tm.upSub, Shape.symbol, Shape.weaken, Symbol.term,
    Tm.lift, Isotope.BoundCtx.Renaming.succ]
  rfl

theorem changed_AB : shAB.open oneAtom tChangedBody =
    openAB (.inl (.pair (.bv 2) (.bv 2))) (.inl (.pair (.bv 1) (.bv 2))) := by
  simp [Shape.open, tChangedBody, body, Tm.bsubst, Tm.upSub, Shape.symbol, Shape.weaken, Symbol.term,
    Symbol.rename, Tm.lift, Isotope.BoundCtx.Renaming.succ, Isotope.BoundCtx.Renaming.comp]
  rfl

theorem changed_C : shC.open oneAtom tChangedBody =
    openC (.inl (.pair (.bv 2) (.bv 2))) (.inr (.bv 1)) := by
  simp [Shape.open, tChangedBody, body, Tm.bsubst, Tm.upSub, Shape.symbol, Shape.weaken, Symbol.term,
    Tm.lift, Isotope.BoundCtx.Renaming.succ]
  rfl

/-- The tested branch at `inl (a, b)`, keeping `inl (a, j)`. -/
theorem frag_tested (j : Fin 4) (hj : (cAB.snoc (.base ())).get j = .base ()) :
    Frag (false : Bool) cAB (.case (.op .look (.bv 1)) (keepT (.inl (.pair (.bv 1) (.bv j)))) .unit) :=
  .case ShOp.look (.var 1 () rfl : Symbol cAB (.base ())) look_trg rfl
    (.req ShOp.keep (.inl (.pair (.var 1 () rfl) (.var j () hj)) : Symbol (cAB.snoc (.base ())) replyTy)
      keep_eff (.ret .unit trivial))
    (.ret .unit trivial)

theorem frag_keep_inr : Frag (false : Bool) cC (keepT (.inr (.bv 0))) :=
  .req ShOp.keep (.inr (.var 0 () rfl) : Symbol cC replyTy) keep_eff (.ret .unit trivial)

/-- At the shape `inl (a, b)`, the continuation of `t` keeps `inl (a, b)`
after testing `look(b)`; at `inr c`, it keeps `inr c`. -/
theorem shapeFrag_t : ShapeFrag (false : Bool) oneAtom ShOp.fetch tBody := by
  intro s
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁; cases s₂
      change Frag false cAB (shAB.open oneAtom tBody)
      rw [t_AB]
      refine .caseInl (.beta (.pair .bv .bv) (.pairLet (.beta .bv (.beta .bv ?_))))
      exact frag_tested 2 rfl
  | inr s =>
    cases s
    change Frag false cC (shC.open oneAtom tBody)
    rw [t_C]
    exact .caseInr (.beta .bv frag_keep_inr)

theorem shapeFrag_rebuilt : ShapeFrag (false : Bool) oneAtom ShOp.fetch tRebuiltBody := by
  intro s
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁; cases s₂
      change Frag false cAB (shAB.open oneAtom tRebuiltBody)
      rw [rebuilt_AB]
      refine .caseInl (.beta (.pair .bv .bv) (.pairLet (.beta .bv (.beta .bv ?_))))
      exact frag_tested 2 rfl
  | inr s =>
    cases s
    change Frag false cC (shC.open oneAtom tRebuiltBody)
    rw [rebuilt_C]
    exact .caseInr (.beta .bv frag_keep_inr)

/-- The changed program keeps `inl (a, a)` on the tested branch. -/
theorem shapeFrag_changed : ShapeFrag (false : Bool) oneAtom ShOp.fetch tChangedBody := by
  intro s
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁; cases s₂
      change Frag false cAB (shAB.open oneAtom tChangedBody)
      rw [changed_AB]
      refine .caseInl (.beta (.pair .bv .bv) (.pairLet (.beta .bv (.beta .bv ?_))))
      exact frag_tested 1 rfl
  | inr s =>
    cases s
    change Frag false cC (shC.open oneAtom tChangedBody)
    rw [changed_C]
    exact .caseInr (.beta .bv frag_keep_inr)

/-- The reply of `halt` is empty: no shape. -/
theorem shapeFrag_halt (k : Tm Empty ShOp 2) : ShapeFrag (false : Bool) oneAtom ShOp.halt k :=
  fun s => nomatch s

end Syntax

section Native

/-- The common normal form at `inl (a, b)`: test `look(b)`, keep `inl (a, b)`. -/
abbrev nAB : Tm Empty ShOp 3 := .case (.op .look (.bv 1)) (keepT (.inl (.pair (.bv 1) (.bv 2)))) .unit
/-- The common normal form at `inr c`: keep `inr c`. -/
abbrev nC : Tm Empty ShOp 2 := keepT (.inr (.bv 0))

/-- The opening at `inl (a, b)` reduces natively: the case on the built
injection (`caseBetaL`), the destructuring of the built pair (`pairBeta`),
and the lets (`letBeta`). -/
theorem t_red_AB : Equiv false Γ₀ cAB (shAB.open oneAtom tBody) nAB .unit := by
  rw [t_AB]
  refine (Equiv.caseBetaL (B := .base ()) (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  refine (Equiv.letBeta (.pair .bv .bv) (by repeat' constructor) (by repeat' constructor)).trans ?_
  refine (Equiv.pairBeta (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  refine (Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

theorem rebuilt_red_AB : Equiv false Γ₀ cAB (shAB.open oneAtom tRebuiltBody) nAB .unit := by
  rw [rebuilt_AB]
  refine (Equiv.caseBetaL (B := .base ()) (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  refine (Equiv.letBeta (.pair .bv .bv) (by repeat' constructor) (by repeat' constructor)).trans ?_
  refine (Equiv.pairBeta (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  refine (Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

/-- The opening at `inr c` reduces by `caseBetaR` and `letBeta`. -/
theorem t_red_C : Equiv false Γ₀ cC (shC.open oneAtom tBody) nC .unit := by
  rw [t_C]
  refine (Equiv.caseBetaR (A := .product (.base ()) (.base ())) (by repeat' constructor)
    (by repeat' constructor) (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

theorem rebuilt_red_C : Equiv false Γ₀ cC (shC.open oneAtom tRebuiltBody) nC .unit := by
  rw [rebuilt_C]
  refine (Equiv.caseBetaR (A := .product (.base ()) (.base ())) (by repeat' constructor)
    (by repeat' constructor) (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

/-- **Native reassembly.** Keeping the whole reply is natively keeping it
rebuilt from its components: at each reply shape both openings reduce to
the same program, and shape extensionality (`shape_ext_at`) reassembles. -/
theorem rebuilt_equal : AbortEquiv false Γ₀ oneAtom t tRebuilt .unit := by
  refine Refinement.let₁ (Refinement.refl dFetch.toHasType) ?_
  refine MixedProofs.shape_ext_at replyTy dTBody.toHasType dRebuiltBody.toHasType (fun s => ?_)
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁; cases s₂
      exact .equiv (t_red_AB.trans rebuilt_red_AB.symm)
  | inr s =>
    cases s
    exact .equiv (t_red_C.trans rebuilt_red_C.symm)

/-- **No reply shape.** After `halt`, whose reply is empty, any two
continuations are natively equal; the request itself stays. -/
theorem halt_equal : AbortEquiv false Γ₀ oneAtom hUnit hKeep .unit :=
  Refinement.let₁ (Refinement.refl (Derivation.op (f := ShOp.halt)
      (varDerivation (Φ := ShOp) (Δ := oneAtom) 0 rfl) : Derivation ShOp Γ₀ oneAtom _ _).toHasType)
    (MixedProofs.shape_ext_at .empty .unit (by repeat' constructor) (fun s => nomatch s))

end Native

section Runs

abbrev five : CVal Unit ShOp (.base ()) := (Code.input 5 : Code ShOp)
abbrev seven : CVal Unit ShOp (.base ()) := (Code.input 7 : Code ShOp)
abbrev nine : CVal Unit ShOp (.base ()) := (Code.input 9 : Code ShOp)

/-- `look(input 7) = inl (input 9)`. -/
noncomputable def ch : Choice Unit ShOp := pinChoice leftChoice ShOp.look (Code.input 7) (Sum.inl nine)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

noncomputable def env : BoundEnv (CVal Unit ShOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit ShOp (.base ()))

/-- The reply `inl (a, b)` with `a = input 5` and `b = input 7`, read at the
shape's context `x, b, a`. -/
noncomputable def envAB : BoundEnv (CVal Unit ShOp) cAB := (env.snoc seven).snoc five

theorem envAB_separated : Separated envAB := by
  intro i j a b hi hj h
  have hh : HEq (envAB i) (envAB j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

/-- The normal form at `inl (a, b)`, keeping `inl (a, j)`. -/
def dN (j : Fin 4) (hj : (cAB.snoc (.base ())).get j = .base ()) :
    Derivation ShOp Γ₀ cAB (.case (.op .look (.bv 1)) (keepT (.inl (.pair (.bv 1) (.bv j)))) .unit)
      .unit :=
  .case (opDerivation look_trg (Symbol.var 1 () rfl : Symbol cAB (.base ())).derivation)
    (.let₁ (.op (f := ShOp.keep)
      (Symbol.inl (Symbol.pair (.var 1 () rfl) (.var j () hj)) : Symbol (cAB.snoc (.base ())) replyTy).derivation)
      .unit) .unit

theorem look_b : (choiceModel false ch).eval ShOp.look
    ((Free.ofSymbol (Φ := ShOp) (pe := false) (.var 1 () rfl : Symbol cAB (.base ()))).eval envAB) =
      pure (cast (congrArg (CVal Unit ShOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem pending_arg_inj {X : Type} {f : ShOp}
    {x y : CVal Unit ShOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit ShOp (instrTrg (τ := Ty Unit) f) → CObs Unit ShOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- At the reply `inl (input 5, input 7)`, `look(b)` answers `inl` and the
normal form keeps `inl (a, j)`. -/
private theorem run_N (j : Fin 4) (hj : (cAB.snoc (.base ())).get j = .base ()) :
    mrun (choiceModel false ch) (dN j hj) envAB =
      (pending ShOp.keep ((Free.ofSymbol (Φ := ShOp) (pe := false)
        (Symbol.inl (Symbol.pair (.var 1 () rfl) (.var j () hj)) :
          Symbol (cAB.snoc (.base ())) replyTy)).eval (envAB.snoc nine)) >>= fun y =>
        mrun (choiceModel false ch) (Derivation.unit (Φ := ShOp) (Γ := Γ₀)
          (β := (cAB.snoc (.base ())).snoc .unit)) ((envAB.snoc nine).snoc y)) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ envAB look_b).trans
    (ReplyQueryProofs.mrun_request keep_eff _ _ _)

theorem changed_red_AB : Equiv false Γ₀ cAB (shAB.open oneAtom tChangedBody)
    (.case (.op .look (.bv 1)) (keepT (.inl (.pair (.bv 1) (.bv 1)))) .unit) .unit := by
  rw [changed_AB]
  refine (Equiv.caseBetaL (B := .base ()) (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  refine (Equiv.letBeta (.pair .bv .bv) (by repeat' constructor) (by repeat' constructor)).trans ?_
  refine (Equiv.pairBeta (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  refine (Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

/-- **A changed nested component separates.** When `fetch` replies
`inl (input 5, input 7)` and `look(input 7) = inl`, `t` keeps the whole reply
`inl (input 5, input 7)` and `tChanged` keeps `inl (input 5, input 5)`. The
request is cancelled at the shape reply (`shape_cancel`). -/
theorem changed_separates : ¬ ValidAt false dT dTChanged := by
  intro h
  have runs := fun ρ => SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h ρ
  let dot : Derivation ShOp Γ₀ cAB (shAB.open oneAtom tBody) .unit :=
    Classical.choice (Derivation.ofHasType (shAB.open_typed dTBody.toHasType))
  let dou : Derivation ShOp Γ₀ cAB (shAB.open oneAtom tChangedBody) .unit :=
    Classical.choice (Derivation.ofHasType (shAB.open_typed dChangedBody.toHasType))
  have hc := ShapeReplyProofs.shape_cancel ch_total fetch_eff
    (.var 0 () rfl : Symbol oneAtom (.base ())) dTBody dChangedBody shAB dot dou envAB
    envAB_separated (runs _)
  have e1 := ReplyQueryProofs.choiceRuns_of_abortEquiv (dN 2 rfl) dot (.equiv t_red_AB.symm) ch
    ch_total envAB envAB_separated
  have e2 := ReplyQueryProofs.choiceRuns_of_abortEquiv dou (dN 1 rfl) (.equiv changed_red_AB) ch
    ch_total envAB envAB_separated
  have run := (run_N 2 rfl).symm.trans (e1.trans (hc.trans (e2.trans (run_N 1 rfl))))
  have values : (Sum.inl ((Code.input 5 : Code ShOp), (Code.input 7 : Code ShOp)) :
      CVal Unit ShOp replyTy) = Sum.inl (Code.input 5, Code.input 5) := pending_arg_inj run
  have e := congrArg (fun v : CVal Unit ShOp replyTy => match v with
    | Sum.inl p => p.2
    | Sum.inr _ => (Code.input 0 : Code ShOp)) values
  exact absurd (Code.input.inj e) (by decide)

theorem changed_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tChanged .unit :=
  fun hab => changed_separates (validAt_of_abortEquiv dT dTChanged hab)

/-- **The request is observed without reply shapes.** `r ← halt(x); ()`
differs from the program `r ← fetch(x); …`, and from `()`. -/
theorem halt_observed : ¬ ValidAt false dHUnit dT := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have heads := (ReplyQueryProofs.mrun_request halt_eff (.var 0 () rfl : Symbol oneAtom (.base ()))
    (Derivation.unit (Φ := ShOp) (Γ := Γ₀) (β := oneAtom.snoc .empty)) env).symm.trans
    (run.trans (ReplyQueryProofs.mrun_request fetch_eff (.var 0 () rfl : Symbol oneAtom (.base ()))
      dTBody env))
  obtain ⟨hg, -⟩ := ClosureProofs.heads heads
  cases hg

theorem halt_not_unit : ¬ ValidAt false dHUnit (Derivation.unit (Φ := ShOp) (Γ := Γ₀) (β := oneAtom)) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have heads := (ReplyQueryProofs.mrun_request halt_eff (.var 0 () rfl : Symbol oneAtom (.base ()))
    (Derivation.unit (Φ := ShOp) (Γ := Γ₀) (β := oneAtom.snoc .empty)) env).symm.trans run
  exact SpineAlignProofs.pure_ne_pending heads.symm

end Runs

/-- **Completeness on the syntax.** `t` against any program that sends one
effectful request first and whose continuation is in the fragment at every
reply shape. -/
theorem complete_t (g' : ShOp) (a' : Symbol oneAtom (instrSrc (τ := Ty Unit) g'))
    {u : Tm Empty ShOp 2} (du : Derivation ShOp Γ₀ (oneAtom.snoc (instrTrg (τ := Ty Unit) g')) u .unit)
    (hg' : ¬ IsPure (false : Bool) g') (hu : ShapeFrag (false : Bool) oneAtom g' u) :
    AbortEquiv false Γ₀ oneAtom t (.let₁ (.op g' a'.term) u) .unit ↔
      ValidAt false dT (.let₁ (.op (f := g') a'.derivation) du) :=
  ShapeReplyProofs.shape_iff pureSum ShOp.fetch g' (.var 0 () rfl : Symbol oneAtom (.base ())) a'
    dTBody du fetch_eff hg' shapeFrag_t hu



end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example.ExampleProofs
