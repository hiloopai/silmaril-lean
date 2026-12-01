module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree

/-! # Proofs for two nested shape requests with a re-test at a different depth -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (PCtx upd upd_self upd_ne)
open ShapeTreeProofs (der typed)

theorem look_pure : IsPure (false : Bool) StOp.look := rfl
theorem fetch_eff : ¬ IsPure (false : Bool) StOp.fetch := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) StOp.keep := fun h => by cases h
theorem halt_eff : ¬ IsPure (false : Bool) StOp.halt := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := StOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | fetch => cases hf
  | keep => cases hf
  | halt => cases hf

/-- Every reply shape is `inl (a, b)` or `inr c`. -/
theorem shape_cases {M : Shape replyTy → Prop} (hAB : M shAB) (hC : M shC) : ∀ s, M s := by
  intro s
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁
      cases s₂
      exact hAB
  | inr s =>
    cases s
    exact hC

theorem shC_ne : shAB ≠ shC := fun h => by cases h

section OK

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keep_ops (v : Symbol Γ (.base ())) : (keepT v).OpsOK (false : Bool) := ⟨keep_eff, fun _ => trivial⟩
theorem keep_ret (v : Symbol Γ (.base ())) : (keepT v).RetOK (false : Bool) (keepF v) :=
  fun _ => ⟨.unit, trivial⟩

theorem br_ops {X : ShapeTree StOp ((Γ.snoc (.base ())).snoc (.base ()))} {Y : ShapeTree StOp (Γ.snoc (.base ()))}
    (hX : X.OpsOK (false : Bool)) (hY : Y.OpsOK (false : Bool)) : ∀ s, (br X Y s).OpsOK (false : Bool) :=
  shape_cases (M := fun s => (br X Y s).OpsOK false) hX hY

theorem br_ret {X : ShapeTree StOp ((Γ.snoc (.base ())).snoc (.base ()))} {Y : ShapeTree StOp (Γ.snoc (.base ()))}
    {FX : X.Fill .unit} {FY : Y.Fill .unit} (hX : X.RetOK (false : Bool) FX) (hY : Y.RetOK (false : Bool) FY) :
    ∀ s, (br X Y s).RetOK (false : Bool) (brF FX FY s) :=
  shape_cases (M := fun s => (br X Y s).RetOK false (brF FX FY s)) hX hY

end OK

theorem prog_ops {X : ShapeTree StOp cAB'} (hX : X.OpsOK (false : Bool)) : (prog X).OpsOK (false : Bool) :=
  ⟨fetch_eff, br_ops ⟨look_pure, ⟨fetch_eff, br_ops hX (keep_ops _)⟩, trivial⟩ trivial⟩

theorem prog_ret {X : ShapeTree StOp cAB'} {FX : X.Fill .unit} (hX : X.RetOK (false : Bool) FX) :
    (prog X).RetOK (false : Bool) (progF FX) :=
  br_ret ⟨br_ret hX (keep_ret _), ⟨.unit, trivial⟩⟩ ⟨.unit, trivial⟩

theorem retest_ops : retest.OpsOK (false : Bool) := ⟨look_pure, keep_ops _, trivial⟩
theorem retest_ret : retest.RetOK (false : Bool) retestF := ⟨keep_ret _, ⟨.unit, trivial⟩⟩

section Closure

/-- The top branches of `prog pruned`. -/
abbrev k₁ : (s : Shape replyTy) → Tm Empty StOp (s.extend oneAtom).1 :=
  fun s => (br (mid pruned) .leaf s).term (brF (X := mid pruned) (Y := .leaf) (midF prunedF)
    (uLeaf (Γ := oneAtom.snoc (.base ()))) s)
/-- The branches of the second request. -/
abbrev k₂ : (s : Shape replyTy) → Tm Empty StOp (s.extend cY).1 :=
  fun s => (br pruned (keepT (.var 0 () rfl)) s).term
    (brF prunedF (keepF (Γ := cY.snoc (.base ())) (.var 0 () rfl)) s)

/-- The closure down to the innermost branch: the first request at
`inl (a, b)`, the pin `look(a) = inl y`, the second request at
`inl (a', b')`. -/
noncomputable abbrev c₂ : PCtx StOp oneAtom .unit cAB' :=
  ((PCtx.root.shapeS StOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) shAB k₁ (fun _ => typed _ _)).left
    StOp.look (.var (0 : Fin 3) () rfl : Symbol cAB (.base ())) look_trg .unit .unit).shapeS StOp.fetch
      (.var (2 : Fin 4) () rfl : Symbol cY (.base ())) shAB k₂ (fun _ => typed _ _)

theorem c₂_ok : c₂.OK (false : Bool) := ⟨fetch_eff, look_pure, fetch_eff, trivial⟩

theorem c₂_distinct : SumTreeProofs.Distinct c₂.path :=
  ClosureProofs.shPath_distinct shAB _ ⟨List.not_mem_nil, trivial⟩

/-- Each program is the closure filled with its innermost branch. -/
theorem prog_eq (X : ShapeTree StOp cAB') (F : X.Fill .unit) : (prog X).term (progF F) = c₂.fill (X.term F) := by
  have e₂ : (fun s => (br X (keepT (.var 0 () rfl)) s).term (brF F (keepF (Γ := cY.snoc (.base ())) (.var 0 () rfl)) s)) =
      upd k₂ shAB (X.term F) := funext fun s =>
    shape_cases (M := fun s => (br X (keepT (.var 0 () rfl)) s).term
      (brF F (keepF (Γ := cY.snoc (.base ())) (.var 0 () rfl)) s) = upd k₂ shAB (X.term F) s)
      (upd_self k₂ shAB (X.term F)).symm (upd_ne (s := shAB) k₂ (X.term F) shC_ne).symm s
  have e₁ : (fun s => (br (mid X) .leaf s).term (brF (X := mid X) (Y := .leaf) (midF F)
      (uLeaf (Γ := oneAtom.snoc (.base ()))) s)) = upd k₁ shAB ((mid X).term (midF F)) := funext fun s =>
    shape_cases (M := fun s => (br (mid X) .leaf s).term (brF (X := mid X) (Y := .leaf) (midF F)
      (uLeaf (Γ := oneAtom.snoc (.base ()))) s) = upd k₁ shAB ((mid X).term (midF F)) s)
      (upd_self k₁ shAB _).symm (upd_ne k₁ _ shC_ne).symm s
  have h₂ : (mid X).term (midF F) = Tm.case (.op StOp.look (.bv 0))
      (Tm.let₁ (.op StOp.fetch (.bv 2)) (Shape.disp replyTy cY (upd k₂ shAB (X.term F)))) .unit :=
    congrArg (fun u => Tm.case (.op StOp.look (.bv 0)) (Tm.let₁ (.op StOp.fetch (.bv 2))
      (Shape.disp replyTy cY u)) .unit) e₂
  exact (congrArg (fun φ => Tm.let₁ (.op StOp.fetch (.bv 0)) (Shape.disp replyTy oneAtom φ)) e₁).trans
    (congrArg (fun t => Tm.let₁ (.op StOp.fetch (.bv 0)) (Shape.disp replyTy oneAtom (upd k₁ shAB t))) h₂)

/-- The pin `look(a) = inl y` is known two shape requests deeper, with `a`
and `y` the third and fourth slots of `x, b, a, y, b', a'`. -/
theorem known_look : TreeRepeatProofs.lookupK c₂.kn ⟨StOp.look, .var 3 () rfl⟩ =
    (some (.inl (.bv 2)) : Option (Tm Empty StOp 6)) := by
  have hk : (branchKey StOp.look (.var 0 () rfl : Symbol cAB (.base ())) (.base ())).rename (shAB.weaken cY) =
      (⟨StOp.look, (.var (3 : Fin 6) () rfl : Symbol cAB' (.base ()))⟩ : Query StOp cAB') := rfl
  change TreeRepeatProofs.lookupK [(_, _)] _ = _
  simp only [TreeRepeatProofs.lookupK]
  split
  · rfl
  · next h => exact absurd hk h

/-- The re-test as a control tree, to be read through the closure. -/
@[expose] def retestC : ControlTree StOp cAB' :=
  .node StOp.look (.var 3 () rfl) look_trg (.req StOp.keep (.var 1 () rfl) .leaf) .leaf

@[expose] def retestCF : retestC.Fill .unit :=
  (uLeaf (Γ := (cAB'.snoc (.base ())).snoc .unit), uLeaf (Γ := cAB'.snoc .unit))

theorem read_retest : ControlNormalProofs.termP retestC retestCF c₂.kn =
    (.case (.inl (.bv 2)) (.let₁ (.op StOp.keep (.bv 1)) .unit) .unit : Tm Empty StOp 6) := by
  have hs : TreePruneProofs.scrut c₂.kn ⟨StOp.look, .var 3 () rfl⟩ = (.inl (.bv 2) : Tm Empty StOp 6) := by
    change (TreeRepeatProofs.lookupK c₂.kn _).getD _ = _
    rw [known_look]
    rfl
  change Tm.case (TreePruneProofs.scrut c₂.kn ⟨StOp.look, .var 3 () rfl⟩) _ _ = _
  rw [hs]
  rfl

theorem retest_red : Equiv false Γ₀ cAB' (.case (.inl (.bv 2)) (.let₁ (.op StOp.keep (.bv 1)) .unit) .unit)
    (pruned.term prunedF) .unit := by
  change Equiv false Γ₀ cAB' _ (.let₁ (.op StOp.keep (.bv 0)) .unit) .unit
  refine (Equiv.caseBetaL (A := .base ()) (B := .unit) (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

/-- **A re-test two shape requests deeper is pruned.** The pin `look(a) =
inl y`, keyed on a nested component of the first reply, reaches the branch
of the second request (`PCtx.read` at two `PCtx.shapeS` steps). -/
theorem retest_equal :
    Equiv false Γ₀ oneAtom ((prog retest).term (progF retestF)) ((prog pruned).term (progF prunedF)) .unit := by
  rw [prog_eq, prog_eq]
  have R := PCtx.read c₂ c₂_ok c₂_distinct retestC retestCF
  change Equiv false Γ₀ oneAtom (c₂.fill (retest.term retestF))
    (c₂.fill (ControlNormalProofs.termP retestC retestCF c₂.kn)) .unit at R
  exact R.trans ((congrArg (fun x => Equiv false Γ₀ oneAtom (c₂.fill x)
    (c₂.fill (pruned.term prunedF)) .unit) read_retest).mpr (PCtx.fill_equiv c₂ retest_red))

end Closure

section Runs

abbrev ci (k : Nat) : CVal Unit StOp (.base ()) := (Code.input k : Code StOp)
abbrev cx : CVal Unit StOp (.base ()) := ci 0

/-- `x, b, a, y, b', a'` read as six distinct inputs. -/
noncomputable def env6 : BoundEnv (CVal Unit StOp) cAB' :=
  (((((BoundEnv.snoc (fun i => i.elim0) cx : BoundEnv (CVal Unit StOp) oneAtom).snoc (ci 1)).snoc
    (ci 2)).snoc (ci 3)).snoc (ci 4)).snoc (ci 5)

theorem env6_separated : Separated env6 := by
  intro i j a b hi hj h
  have hh : HEq (env6 i) (env6 j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

private theorem pending_arg_inj {X : Type} {f : StOp}
    {x y : CVal Unit StOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit StOp (instrTrg (τ := Ty Unit) f) → CObs Unit StOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- `keep(v); ()` with its request first. -/
def keepD {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Symbol Γ (.base ())) :
    Derivation StOp Γ₀ Γ ((keepT v).term (keepF v)) .unit :=
  .let₁ (.op (f := StOp.keep) v.derivation) (Derivation.unit (Φ := StOp) (Γ := Γ₀) (β := Γ.snoc .unit))

/-- **A changed nested component separates.** Keeping `b'` instead of `a'`
differs: closed runs descend through both shape requests and the pin
(`PCtx.desc`, which cancels each `fetch` at its shape reply and reifies the
dispatch), where the two `keep` requests carry different atoms. -/
theorem changed_separates (d₂ : Derivation StOp Γ₀ oneAtom ((prog pruned).term (progF prunedF)) .unit)
    (d₃ : Derivation StOp Γ₀ oneAtom ((prog changed).term (progF changedF)) .unit) :
    ¬ ValidAt false d₂ d₃ := by
  intro h
  have H := PCtx.desc c₂ c₂_ok (keepD (.var 0 () rfl : Symbol cAB' (.base ())))
    (keepD (.var 1 () rfl : Symbol cAB' (.base ()))) (fun ch htot ρ sep =>
      (ReplyQueryProofs.choiceRuns_of_abortEquiv _ d₂
        (by rw [← prog_eq]; exact Refinement.refl d₂.toHasType) ch htot ρ sep).trans
      ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv d₃ _
          (by rw [← prog_eq]; exact Refinement.refl d₃.toHasType) ch htot ρ sep)))
  obtain ⟨ch, htot, hcp, -⟩ := SumTreeProofs.build c₂.path c₂_distinct _
    (ClosureProofs.left_total pureSum) env6 env6_separated
  have run := H ch htot env6 env6_separated hcp
  have r₂ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (.var 0 () rfl : Symbol cAB' (.base ()))
    (Derivation.unit (Φ := StOp) (Γ := Γ₀) (β := cAB'.snoc .unit)) env6
  have r₃ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (.var 1 () rfl : Symbol cAB' (.base ()))
    (Derivation.unit (Φ := StOp) (Γ := Γ₀) (β := cAB'.snoc .unit)) env6
  have values : (Code.input 5 : Code StOp) = Code.input 4 := pending_arg_inj (r₂.symm.trans (run.trans r₃))
  exact absurd (Code.input.inj values) (by decide)

theorem changed_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom ((prog retest).term (progF retestF)) ((prog changed).term (progF changedF)) .unit :=
  fun hab => changed_separates (der _ _) (der _ _)
    (validAt_of_abortEquiv _ _ ((AbortEquiv.symm (.equiv retest_equal)).trans hab))

noncomputable def env1 : BoundEnv (CVal Unit StOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) cx

/-- **An empty reply is still observed.** `r ← halt(x); ·` has no reply
shape, so its dispatch has no branch, but it differs from `()`. -/
theorem halt_observed (d₁ : Derivation StOp Γ₀ oneAtom (halts.term haltsF) .unit)
    (d₂ : Derivation StOp Γ₀ oneAtom (unitT.term unitF) .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  have htot := ClosureProofs.left_total (α := Unit) (Φ := StOp) pureSum
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h env1
  have sep : Separated env1 := by
    intro i j _ _ _ _ _
    exact Subsingleton.elim i j
  let D : Derivation StOp Γ₀ (oneAtom.snoc .empty) (.abort (.bv 0)) .unit := .abort (varDerivation 0 rfl)
  have r₁ := ReplyQueryProofs.mrun_request (ch := SumPayloadProofs.leftChoice) halt_eff
    (.var 0 () rfl : Symbol oneAtom (.base ())) D env1
  obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (pe := (false : Bool)) (ch := SumPayloadProofs.leftChoice)
    (Derivation.unit (Φ := StOp) (Γ := Γ₀) (β := oneAtom)) (Pure.unit (pureEff := (false : Bool))) trivial env1
  exact SpineAlignProofs.pure_ne_pending (hv.symm.trans ((ShapeTreeProofs.runs_eq _ d₂ _ htot env1 sep).trans
    (run.symm.trans ((ShapeTreeProofs.runs_eq d₁ _ _ htot env1 sep).trans r₁))))

end Runs

/-- **Completeness for the nested program against any shape tree.** -/
theorem complete (Y : ShapeTree StOp oneAtom) (G : Y.Fill .unit) (hY : Y.OpsOK (false : Bool))
    (rY : Y.RetOK false G) (d₁ : Derivation StOp Γ₀ oneAtom ((prog retest).term (progF retestF)) .unit)
    (d₂ : Derivation StOp Γ₀ oneAtom (Y.term G) .unit) :
    AbortEquiv false Γ₀ oneAtom ((prog retest).term (progF retestF)) (Y.term G) .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.tree_iff pureSum (prog retest) Y (progF retestF) G (prog_ops retest_ops) hY
    (prog_ret retest_ret) rY d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeExample.ExampleProofs
