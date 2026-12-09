module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! `\AA` under INSTANCE replay (Specifying Systems §§16.2.4, 17.8).

`\EE x : F` holds on `σ` iff `F` holds on some `τ` with `σ ∼ₓ τ`: equal up to
stuttering except at `x` (p. 316). `\AA x : F` is `¬\EE x : ¬F` (p. 315). Unlike
ENABLED, WF, SF, `\cdot` and `-+->`, the binder is explicit, so instantiation
distributes over both quantifiers (p. 337, note 9). Substitution only renames the
binder apart from the substituted expressions.

The fixture reads `hiding/HidingHome.tla` through `hiding/HidingHost.tla`. In
`NoDelay == \AA h : (h = FALSE /\ [][h = TRUE /\ h' = FALSE]_x) => [](x = TRUE)`,
a hidden `h` that starts FALSE licenses a change of `x` only on a step where
`h` falls from TRUE to FALSE. The host declares its own `h` and replays
`I!NoDelay` with `x <- h`.
* Binding: the replayed binder keeps its home coordinate, which differs from the
  host `h` that `x` now reads. The captured text is illegal in the host
  (`HidingCaptured.tla`). Read without a host `h` (`CapturedReading.tla`), it fails
  on every behavior; the replay holds exactly when the host `h` is always TRUE.
* Distribution: `I!NoDelay` agrees on every behavior with `\AA k : K(k)!Body`, the
  host-side quantification of the instantiated body.
* Stuttering: the witnesses range over stutter-equivalent extensions. A
  quantifier over extensions with exactly the visible projection holds on a
  behavior where `h` falls at its first step, and the replayed `\AA` fails there.
* Pullback: the replay agrees with the home `NoDelay` at the image of the state
  map, by the general law `Formula.sat_forallFlex_map_iff`. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.UniversalReplay

open DataElab DataElab.Temporal Resolution

private meta abbrev signature : ExternalSignature := fun _ => none
private meta def directory : System.FilePath := "tests/semantics/tla-temporal-source"

meta section

open Lean

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.Quantifier

private def parseFile (path : System.FilePath) : IO Surface.Module := do
  let text ← IO.FS.readFile (directory / path)
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def parseText (text : String) : IO Surface.Module :=
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def pairOf (hostSource : Surface.Module) (host : ModuleId) (homeSource : Surface.Module)
    (home : ModuleId) : IO CheckedRegistry :=
  IO.ofExcept ((resolveWith .instanceSyntax
    [(host, .parsed hostSource [(home, home)]), (home, .parsed homeSource [])] host).mapError reprStr)

private def pair (hostPath : System.FilePath) (host : ModuleId) (homePath : System.FilePath)
    (home : ModuleId) : IO CheckedRegistry := do
  pairOf (← parseFile hostPath) host (← parseFile homePath) home

private def fixture : IO CheckedRegistry :=
  pair "hiding/HidingHost.tla" "HidingHost" "hiding/HidingHome.tla" "HidingHome"

private def single (path : System.FilePath) (name : ModuleId) : IO CheckedRegistry := do
  let source ← parseFile path
  IO.ofExcept ((resolveWith .levelSyntax [(name, .parsed source [])] name).mapError reprStr)

private def bindingOf (registry : CheckedRegistry) (name : String) : IO BindingId := do
  let some binding := (registry.moduleAt registry.root).bind (·.bindingAt (.ident name))
    | throw (IO.userError s!"missing definition {name}")
  return binding.id

private def formulaIn (registry : CheckedRegistry) (name : String) (universalReplay := true)
    (enabledReplay weakFairReplay strongFairReplay : Bool := false) :
    IO (Except Temporal.Diagnostic (CheckedFormula signature)) := do
  return lowerFormula registry [] signature 64 (← bindingOf registry name) (enabledReplay := enabledReplay)
    (weakFairReplay := weakFairReplay) (strongFairReplay := strongFairReplay)
    (universalReplay := universalReplay)

private partial def quoteData (term : DataElab.Term signature) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields =>
    mkAppN (mkConst ctor) (#[mkConst ``signature, mkConst ``Fragment.core] ++ fields)
  match term with
  | .flexible id => return node ``DataElab.Term.flexible #[toExpr id]
  | .boolean value => return node ``DataElab.Term.boolean #[toExpr value]
  | .prime site operand => return node ``DataElab.Term.prime #[toExpr site, ← quoteData operand]
  | .eq neg l r => return node ``DataElab.Term.eq #[toExpr neg, ← quoteData l, ← quoteData r]
  | _ => throwError "unexpected fixture data term: {reprStr term}"

private def quoteChecked (e : ScopedExpr signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePred : Predicate signature → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteChecked e]
  | .binary op p q => do Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePred p, ← quotePred q]
  | _ => throwError "unexpected fixture predicate"

private def quoteObs (obs : Observation signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkListLit (mkApp2 (mkConst ``ScopedExpr) (mkConst ``signature) (mkConst ``Fragment.core))
    (← obs.mapM quoteChecked)

private partial def quoteForm : Form signature → Elab.Term.TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePred p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm p, ← quoteForm q]
  | .flexQuant kind id p => do Meta.mkAppM ``Form.flexQuant #[toExpr kind, toExpr id, ← quoteForm p]
  | .always p => do Meta.mkAppM ``Form.always #[← quoteForm p]
  | .alwaysBracket p obs => do Meta.mkAppM ``Form.alwaysBracket #[← quotePred p, ← quoteObs obs]
  | _ => throwError "unexpected fixture temporal form"

private def emitIn (registry : IO CheckedRegistry) (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← formulaIn (← registry) name with
  | .ok formula => quoteForm formula.form
  | .error problem => throwError "{name}: {reprStr problem}"

/-- A one-definition instancee `Inner` with variable `x`, replayed by `Host` as `I!Out`. -/
private def inline (body : String) : IO CheckedRegistry := do
  pairOf (← parseText "---- MODULE Host ----\nVARIABLE z\nI == INSTANCE Inner WITH x <- z\nResult == I!Out\n====")
    "Host" (← parseText s!"---- MODULE Inner ----\nVARIABLE x\nOut == {body}\n====") "Inner"

end

/-! ## Controls on admission and binding -/

open Lean in
run_cmd do
  let registry ← fixture
  -- Level replay checks the whole instancee, so both host definitions stop at the home
  -- `\AA` (`NoDelay`, unit 1) without the opt-in, whatever the other opt-ins.
  for name in ["Bound", "Distributed"] do
    for enabledReplay in [false, true] do
      for weakFairReplay in [false, true] do
        for strongFairReplay in [false, true] do
          let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
              formulaIn registry name false enabledReplay weakFairReplay strongFairReplay
            | throwError "{name} lowered without the universal opt-in"
          unless origin = ⟨"HidingHome", [.unit 1, .body]⟩ do
            throwError "{name}: unexpected replay origin {reprStr origin}"
  -- With it, the replayed binder keeps its own home coordinate, apart from the host `h`
  -- that the substituted `x` reads.
  let homeBinder : BindingId := .declared ⟨"HidingHome", [.unit 1, .body, .binder 0]⟩
  let hostH : BindingId := .declared ⟨"HidingHost", [.unit 0, .member 0]⟩
  let .ok bound ← formulaIn registry "Bound" | throwError "Bound was rejected with the opt-in"
  let .flexQuant .forall binder (.binary .implies _ (.always (.state (.data conclusion)))) := bound.form
    | throwError "Bound lowered to another form"
  unless binder = homeBinder && binder ≠ hostH do
    throwError "Bound: unexpected binder {reprStr binder}"
  let .eq false (.flexible read) (.boolean true) := conclusion.term
    | throwError "Bound: unexpected conclusion {reprStr conclusion.term}"
  unless read = hostH do throwError "Bound: x was not replaced by the host h"
  let .ok distributed ← formulaIn registry "Distributed"
    | throwError "Distributed was rejected with the opt-in"
  let .flexQuant .forall hostBinder _ := distributed.form
    | throwError "Distributed lowered to another form"
  unless hostBinder = .declared ⟨"HidingHost", [.unit 4, .body, .binder 0]⟩ do
    throwError "Distributed: unexpected binder {reprStr hostBinder}"
  -- The captured text binds a name the host declares: the resolver rejects it, as SANY does.
  let captured ← parseFile "hiding/HidingCaptured.tla"
  if (resolveWith .levelSyntax [("HidingCaptured", .parsed captured [])] "HidingCaptured").toOption.isSome then
    throwError "the captured host text resolved"

open Lean in
run_cmd do
  -- The opt-in covers `\AA` only: `\cdot`, `-+->` and a bare ENABLED stay rejected.
  for (dir, host, inner, name) in [("composition", "CompositionHost", "CompositionInner", "Replayed"),
      ("guarantees", "GuaranteeHost", "GuaranteeInner", "Replayed")] do
    let registry ← pair (System.FilePath.mk dir / s!"{host}.tla") host
      (System.FilePath.mk dir / s!"{inner}.tla") inner
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
        formulaIn registry name
      | throwError "{host}: replay was admitted with the universal opt-in"
    unless origin = ⟨inner, [.unit 1, .body]⟩ do
      throwError "{host}: unexpected replay origin {reprStr origin}"
  -- Nor does it admit what a replayed body needs: ENABLED, WF and SF keep their opt-ins.
  for (body, operand) in [(r"ENABLED (x' = TRUE)", [Step.unit 1, .body]),
      (r"\AA h : ENABLED (h' = x)", [.unit 1, .body, .body]),
      (r"\AA h : WF_x(x' = h)", [.unit 1, .body, .body]),
      (r"\AA h : SF_x(x' = h)", [.unit 1, .body, .body])] do
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
        formulaIn (← inline body) "Result"
      | throwError "{body}: replay was admitted with the universal opt-in"
    unless origin = ⟨"Inner", operand⟩ do
      throwError "{body}: unexpected replay origin {reprStr origin}"
  -- A bare action stays rejected as a `\AA` body, as for `\EE` (book §17.2); pinned SANY
  -- gives `\AA h : h' = x` level 3 instead.
  let .error (.levels ⟨origin, .failedRequirement ⟨_, .nonAction _⟩⟩) ←
      formulaIn (← inline r"\AA h : h' = x") "Result"
    | throwError "an action body of a replayed \\AA was admitted"
  unless origin = ⟨"Inner", [.unit 1, .body, .body]⟩ do
    throwError "unexpected action-body origin {reprStr origin}"

/-! ## Parsed denotations -/

private noncomputable def bound : Form signature := by_elab emitIn fixture "Bound"
private noncomputable def distributed : Form signature := by_elab emitIn fixture "Distributed"
private noncomputable def noDelay : Form signature :=
  by_elab emitIn (single "hiding/HidingHome.tla" "HidingHome") "NoDelay"
private noncomputable def captured : Form signature :=
  by_elab emitIn (single "hiding/CapturedReading.tla" "CapturedReading") "Captured"

private def x : BindingId := .declared ⟨"HidingHome", [.unit 0, .member 0]⟩
private def h : BindingId := .declared ⟨"HidingHost", [.unit 0, .member 0]⟩

private def booleans : Booleans Bool := ⟨true, false, (· = true), rfl, by decide, fun _ _ => false⟩

private noncomputable def interp (ops : DataOperations Bool) : Interpretation Bool signature :=
  ⟨ops, booleans, fun _ _ h => nomatch h⟩

private abbrev S := State Bool

private noncomputable def sat (ops : DataOperations Bool) (form : Form signature) : Behavior S → Prop :=
  (form.toFormula (interp ops) (fun _ => false)).Sat

private theorem bool_and (p q : Prop) :
    booleans.holds (Logic.and.eval booleans (booleans.ofProp p) (booleans.ofProp q)) ↔ p ∧ q := by
  classical
  by_cases p <;> by_cases q <;> simp_all [Logic.eval, Logic.holds, Booleans.ofProp,
    Booleans.IsBoolean, booleans]

/-- The body of `NoDelay` on an extension whose visible variable is read by `r`
and whose hidden value is the second component. -/
def body {T : Type} (r : T → Bool) (τ : Behavior (T × Bool)) : Prop :=
  ((τ 0).2 = false ∧ ∀ n, ((τ n).2 = true ∧ (τ (n + 1)).2 = false) ∨ r (τ (n + 1)).1 = r (τ n).1) →
    ∀ n, r (τ n).1 = true

set_option maxRecDepth 4096 in
/-- `I!NoDelay` is `\AA` over the extensions of the host behavior, with `x` read as
the host `h` and the binder at its own coordinate. -/
theorem bound_iff (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops bound σ ↔ ∀ τ : Behavior (S × Bool), StutterEquiv σ (τ.map Prod.fst) → body (· h) τ := by
  unfold sat Form.toFormula Form.toFormulaWith
  rw [show bound = .flexQuant .forall _ _ from rfl, sat_flexQuant_forall]
  refine forall_congr' fun τ => imp_congr_right fun _ => ?_
  simp [Form.toFormulaIn, Form.binaryFormula, Formula.Sat, Formula.Holds, Formula.holds_imp, body,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Observation.evalIn, Term.eval,
    Action.bracket, Action.unchanged, Action.current, Action.prime, extendState, bool_and, Booleans.holds_ofProp, interp, h]
  rfl

set_option maxRecDepth 4096 in
/-- `\AA k : K(k)!Body` is the same quantifier over the instantiated body. -/
theorem distributed_iff (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops distributed σ ↔ ∀ τ : Behavior (S × Bool), StutterEquiv σ (τ.map Prod.fst) → body (· h) τ := by
  unfold sat Form.toFormula Form.toFormulaWith
  rw [show distributed = .flexQuant .forall _ _ from rfl, sat_flexQuant_forall]
  refine forall_congr' fun τ => imp_congr_right fun _ => ?_
  simp [Form.toFormulaIn, Form.binaryFormula, Formula.Sat, Formula.Holds, Formula.holds_imp, body,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Observation.evalIn, Term.eval,
    Action.bracket, Action.unchanged, Action.current, Action.prime, extendState, bool_and, Booleans.holds_ofProp, interp, h]
  rfl

/-- Instantiation distributes over `\AA` (book §17.8): on every behavior. -/
theorem bound_iff_distributed (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops bound σ ↔ sat ops distributed σ := by
  rw [bound_iff, distributed_iff]

/-- Doubling every state gives room for a hidden fall before each visible change. -/
private def doubled : Retiming where
  index i := i / 2
  zero := rfl
  step i := by omega
  cofinal j := ⟨2 * j, by omega⟩

/-- Over stutter-equivalent extensions, the body holds everywhere exactly when the
visible variable is always TRUE: some extension meets the hypothesis. -/
theorem body_all_iff {T : Type} (r : T → Bool) (σ : Behavior T) :
    (∀ τ : Behavior (T × Bool), StutterEquiv σ (τ.map Prod.fst) → body r τ) ↔ ∀ n, r (σ n) = true := by
  constructor
  · intro all n
    let τ : Behavior (T × Bool) := fun i =>
      (σ (i / 2), decide (i % 2 = 1 ∧ r (σ (i / 2 + 1)) ≠ r (σ (i / 2))))
    have projection : τ.map Prod.fst = σ.retime doubled := rfl
    have hyp := all τ (projection ▸ StutterEquiv.retime σ doubled) ⟨by simp [τ], fun i => ?_⟩ (2 * n)
    · simpa [τ] using hyp
    · rcases Nat.mod_two_eq_zero_or_one i with even | odd
      · right
        simp only [τ]
        rw [show (i + 1) / 2 = i / 2 by omega]
      · have next : (i + 1) / 2 = i / 2 + 1 := by omega
        have parity : (i + 1) % 2 = 0 := by omega
        by_cases moved : r (σ (i / 2 + 1)) = r (σ (i / 2))
        · right
          simp only [τ]
          rw [next, moved]
        · left
          simp [τ, next, parity, odd, moved]
  · intro all τ equivalent _ n
    let always : Formula T := .always (.state fun s => r s = true)
    have := (always.sat_stutterInvariant equivalent).1 fun j _ => all j
    exact this n (Nat.zero_le n)

/-- The reference value: the replayed `\AA` holds exactly when the host `h` is always TRUE. -/
theorem bound_iff_always (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops bound σ ↔ ∀ n, σ n h = true := by
  rw [bound_iff]
  exact body_all_iff (· h) σ

/-! ## Separation from the captured reading and from exact-projection witnesses -/

set_option maxRecDepth 4096 in
/-- Read without a host `h`, the captured text fails on every behavior: a hidden `h`
that stays FALSE meets its hypothesis and breaks its conclusion. -/
theorem captured_never (ops : DataOperations Bool) (σ : Behavior S) : ¬ sat ops captured σ := by
  unfold sat Form.toFormula Form.toFormulaWith
  rw [show captured = .flexQuant .forall _ _ from rfl, sat_flexQuant_forall]
  intro all
  have := all (fun n => (σ n, false)) (StutterEquiv.refl σ)
  simp [Form.toFormulaIn, Form.binaryFormula, Formula.Sat, Formula.Holds, Formula.holds_imp,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Observation.evalIn, Term.eval,
    Action.bracket, Action.unchanged, Action.current, Action.prime, extendState, Booleans.holds_ofProp, interp,
    booleans] at this

/-- Every variable is TRUE at every instant. -/
def top : Behavior S := fun _ _ => true

theorem bound_and_not_captured (ops : DataOperations Bool) : sat ops bound top ∧ ¬ sat ops captured top :=
  ⟨(bound_iff_always ops top).2 fun _ => rfl, captured_never ops top⟩

/-- Every variable is TRUE at the first instant and FALSE afterwards. -/
def drop : Behavior S := fun n _ => decide (n = 0)

/-- Over extensions with exactly the visible projection of `drop`, the body holds
vacuously: the hidden value starts FALSE, so it cannot license the first step. -/
theorem drop_exact (τ : Behavior (S × Bool)) (exact : τ.map Prod.fst = drop) : body (· h) τ := by
  rintro ⟨initial, steps⟩
  have h₀ : (τ 0).1 h = true := congrArg (fun s : Behavior S => s 0 h) exact
  have h₁ : (τ 1).1 h = false := congrArg (fun s : Behavior S => s 1 h) exact
  rcases steps 0 with ⟨fell, _⟩ | same
  · exact absurd (initial.symm.trans fell) Bool.false_ne_true
  · exact absurd (h₁.symm.trans (same.trans h₀)) Bool.false_ne_true

/-- The separation: exact-projection witnesses would accept `drop`; the replayed `\AA`,
whose witnesses may insert a stutter step for the hidden fall, rejects it. -/
theorem exact_and_not_bound (ops : DataOperations Bool) :
    (∀ τ : Behavior (S × Bool), τ.map Prod.fst = drop → body (· h) τ) ∧ ¬ sat ops bound drop := by
  refine ⟨drop_exact, fun hb => ?_⟩
  have := (bound_iff_always ops drop).1 hb 1
  simp [drop] at this

/-! ## Agreement with the pullback -/

/-- The body of the home `NoDelay`, read over home states extended by its binder. -/
private noncomputable def homeBody (ops : DataOperations Bool) : Formula (S × Bool) :=
  match noDelay with
  | .flexQuant _ binder p => p.toFormulaIn (interp ops) (fun _ => false)
      (fun _ => (Operations.base (interp ops).data).enum []) (extendState id binder)
  | _ => .state fun _ => False

private theorem noDelay_toFormula (ops : DataOperations Bool) :
    noDelay.toFormula (interp ops) (fun _ => false) = (homeBody ops).forallFlex := rfl

set_option maxRecDepth 4096 in
theorem homeBody_iff (ops : DataOperations Bool) (τ : Behavior (S × Bool)) :
    (homeBody ops).Sat τ ↔ body (· x) τ := by
  simp [homeBody, noDelay, Form.toFormulaIn, Form.binaryFormula, Formula.Sat, Formula.Holds,
    Formula.holds_imp, body, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Observation.evalIn,
    Term.eval, Action.bracket, Action.unchanged, Action.current, Action.prime, extendState, bool_and,
    Booleans.holds_ofProp, interp, x]
  rfl

/-- The host-to-home state map of `I`: `x` reads the host `h`. -/
def homeOf (s : S) : S := fun id => if id = x then s h else s id

/-- The replay agrees on every behavior with the home `NoDelay` at the image of `homeOf`
(`Formula.sat_forallFlex_map_iff`): `\AA`, unlike ENABLED, commutes with the map. -/
theorem bound_iff_pulled (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops bound σ ↔ sat ops noDelay (σ.map homeOf) := by
  unfold sat
  rw [noDelay_toFormula, ← Formula.sat_forallFlex_map_iff homeOf (homeBody ops) σ]
  rw [show (bound.toFormula (interp ops) fun _ => false).Sat σ ↔ _ from bound_iff ops σ]
  refine forall_congr' fun τ => imp_congr_right fun _ => ?_
  rw [homeBody_iff]
  simp [body, homeOf, Behavior.map]

open Lean in
run_cmd do
  let declarations := [``Formula.sat_existsFlex_map_iff, ``Formula.sat_forallFlex_map_iff,
    ``Formula.forallFlex_exact, ``forall_hide_map_iff, ``DataElab.Temporal.sat_flexQuant_forall,
    ``bound_iff, ``distributed_iff, ``bound_iff_distributed, ``body_all_iff, ``bound_iff_always,
    ``captured_never, ``bound_and_not_captured, ``drop_exact, ``exact_and_not_bound, ``homeBody_iff,
    ``bound_iff_pulled]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} \\AA replay declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.UniversalReplay
