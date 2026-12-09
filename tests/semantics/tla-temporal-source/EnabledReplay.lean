module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! `ENABLED` under INSTANCE replay (Specifying Systems §17.8, pp. 335–337).

Instantiation first renames every primed home variable inside `ENABLED A` to a
new symbol bound by `ENABLED`, then substitutes the unprimed ones. So at a host
state `s`, `I!(ENABLED A)` asks for a successor `u` of the *home* space with
`A(f s, u)`, where `f` evaluates the replacements at `s`. Substituting first
would instead give `ENABLED (I!A)`, the pullback `∃ t, A(f s, f t)`, whose
successor is an image of `f`.

The fixture reads `enabled/EnabledHome.tla` through `enabled/EnabledHost.tla`.
`I(a) == INSTANCE EnabledHome WITH x <- a, y <- a` applied to `z` maps the host
state onto the diagonal `x = y`, which is not surjective; `J` maps `x <- z` and
`y <- w`. The opt-in `enabledReplay` lowering produces `Predicate.enabledFrom`. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.EnabledReplay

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

private def parseFile (path : System.FilePath) : IO Surface.Module := do
  let text ← IO.FS.readFile (directory / path)
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

/-- A host module and its instancee, each under its own module name. -/
private def pair (hostPath : System.FilePath) (host : ModuleId) (homePath : System.FilePath)
    (home : ModuleId) : IO CheckedRegistry := do
  let hostSource ← parseFile hostPath
  let homeSource ← parseFile homePath
  IO.ofExcept ((resolveWith .instanceSyntax
    [(host, .parsed hostSource [(home, home)]), (home, .parsed homeSource [])] host).mapError reprStr)

private def fixture : IO CheckedRegistry :=
  pair "enabled/EnabledHost.tla" "EnabledHost" "enabled/EnabledHome.tla" "EnabledHome"

private def homeRegistry : IO CheckedRegistry := do
  let source ← parseFile "enabled/EnabledHome.tla"
  IO.ofExcept ((resolveWith .levelSyntax [("EnabledHome", .parsed source [])] "EnabledHome").mapError reprStr)

private def bindingOf (registry : CheckedRegistry) (name : String) : IO BindingId := do
  let some binding := (registry.moduleAt registry.root).bind (·.bindingAt (.ident name))
    | throw (IO.userError s!"missing definition {name}")
  return binding.id

private def lowerIn (registry : CheckedRegistry) (name : String) (enabledReplay := true) :
    IO (Except Temporal.Diagnostic (CheckedAction signature)) := do
  return lowerAction registry [] signature 64 (← bindingOf registry name) (enabledReplay := enabledReplay)

private partial def quoteData (term : DataElab.Term signature) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields =>
    mkAppN (mkConst ctor) (#[mkConst ``signature, mkConst ``Fragment.core] ++ fields)
  match term with
  | .flexible id => return node ``DataElab.Term.flexible #[toExpr id]
  | .boolean value => return node ``DataElab.Term.boolean #[toExpr value]
  | .prime site operand => return node ``DataElab.Term.prime #[toExpr site, ← quoteData operand]
  | .eq neg l r => return node ``DataElab.Term.eq #[toExpr neg, ← quoteData l, ← quoteData r]
  | .not arg => return node ``DataElab.Term.not #[← quoteData arg]
  | _ => throwError "unexpected fixture data term: {reprStr term}"

private def quoteChecked (e : ScopedExpr signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePred : Predicate signature → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteChecked e]
  | .binary op p q => do Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePred p, ← quotePred q]
  | .enabled p => do Meta.mkAppM ``Predicate.enabled #[← quotePred p]
  | .enabledFrom binds p => do
    let entryType ← Meta.mkAppM ``Prod
      #[mkConst ``BindingId, mkApp2 (mkConst ``ScopedExpr) (mkConst ``signature) (mkConst ``Fragment.core)]
    let entries ← binds.mapM fun (id, e) => do Meta.mkAppM ``Prod.mk #[toExpr id, ← quoteChecked e]
    Meta.mkAppM ``Predicate.enabledFrom #[← Meta.mkListLit entryType entries, ← quotePred p]
  | _ => throwError "unexpected fixture predicate"

private def emitHost (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← lowerIn (← fixture) name with
  | .ok action => quotePred action.predicate
  | .error problem => throwError "{name}: {reprStr problem}"

private def emitHome (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← lowerIn (← homeRegistry) name (enabledReplay := false) with
  | .ok action => quotePred action.predicate
  | .error problem => throwError "{name}: {reprStr problem}"

end

/-! ## Controls on admission -/

open Lean in
run_cmd do
  let registry ← fixture
  let home : Site := ⟨"EnabledHome", [.unit 2, .body]⟩
  -- Without the opt-in, level replay rejects the home module's ENABLED, as before.
  for name in ["Bound", "Pulled", "Onto"] do
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
        lowerIn registry name (enabledReplay := false)
      | throwError "{name} lowered without the ENABLED replay opt-in"
    unless origin = home do throwError "unexpected replay origin {reprStr origin}"
  -- A replayed ENABLED inside the operand of another is outside the slice.
  let .error (.unsupportedFormula site) ← lowerIn registry "NestedBound"
    | throwError "a nested replayed ENABLED was admitted"
  unless site = home do throwError "unexpected nested rejection at {reprStr site}"
  -- SANY rejects a primed actual for a variable replacement (§17.5.5); so does Lean.
  let primed ← pair "enabled/EnabledPrimed.tla" "EnabledPrimed" "enabled/EnabledHome.tla" "EnabledHome"
  let .error (.levels ⟨_, .failedRequirement _⟩) ← lowerIn primed "Bad"
    | throwError "a primed variable replacement was admitted"

open Lean in
run_cmd do
  -- The opt-in covers ENABLED only: `\cdot` and `-+->` replay stay rejected.
  for (dir, host, inner, name) in [("composition", "CompositionHost", "CompositionInner", "Replayed"),
      ("guarantees", "GuaranteeHost", "GuaranteeInner", "Replayed")] do
    let registry ← pair (System.FilePath.mk dir / s!"{host}.tla") host
      (System.FilePath.mk dir / s!"{inner}.tla") inner
    let id ← bindingOf registry name
    let lowered := lowerFormula registry [] signature 32 id (composition := true) (enabledReplay := true)
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) := lowered
      | throwError "{host}: replay was admitted with the ENABLED opt-in"
    unless origin = ⟨inner, [.unit 1, .body]⟩ do
      throwError "{host}: unexpected replay origin {reprStr origin}"
  -- So do fairness, which is defined from ENABLED, and `\AA`.
  for body in [r"WF_x(x' = TRUE)", r"\AA h : h = x"] do
    let homeSource ← IO.ofExcept ((Surface.Parser.parseModule
      s!"---- MODULE Inner ----\nVARIABLE x\nOut == {body}\n====").mapError reprStr)
    let hostSource ← IO.ofExcept ((Surface.Parser.parseModule
      "---- MODULE Host ----\nVARIABLE z\nI == INSTANCE Inner WITH x <- z\nResult == I!Out\n====").mapError reprStr)
    let registry ← IO.ofExcept ((resolveWith .instanceSyntax
      [("Host", .parsed hostSource [("Inner", "Inner")]), ("Inner", .parsed homeSource [])] "Host").mapError reprStr)
    let lowered := lowerFormula registry [] signature 32 (← bindingOf registry "Result") (enabledReplay := true)
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) := lowered
      | throwError "{body}: replay was admitted with the ENABLED opt-in"
    unless origin = ⟨"Inner", [.unit 1, .body]⟩ do
      throwError "{body}: unexpected replay origin {reprStr origin}"

/-! ## Parsed denotations -/

private noncomputable def bound : Predicate signature := by_elab emitHost "Bound"
private noncomputable def pulled : Predicate signature := by_elab emitHost "Pulled"
private noncomputable def swapped : Predicate signature := by_elab emitHost "Swapped"
private noncomputable def swapPulled : Predicate signature := by_elab emitHost "SwapPulled"
private noncomputable def guarded : Predicate signature := by_elab emitHost "Guarded"
private noncomputable def onto : Predicate signature := by_elab emitHost "Onto"
private noncomputable def ontoPulled : Predicate signature := by_elab emitHost "OntoPulled"
private noncomputable def split : Predicate signature := by_elab emitHome "Split"
private noncomputable def swap : Predicate signature := by_elab emitHome "Swap"

private def x : BindingId := .declared ⟨"EnabledHome", [.unit 0, .member 0]⟩
private def y : BindingId := .declared ⟨"EnabledHome", [.unit 0, .member 1]⟩
private def z : BindingId := .declared ⟨"EnabledHost", [.unit 0, .member 0]⟩
private def w : BindingId := .declared ⟨"EnabledHost", [.unit 0, .member 1]⟩

private noncomputable def read (id : BindingId) : ScopedExpr signature := ⟨.flexible id, [], rfl⟩

/-- `I(z)` replaces both home variables by `z`; `J` replaces them by `z` and `w`. -/
private noncomputable def diagonal : List (BindingId × ScopedExpr signature) := [(x, read z), (y, read z)]
private noncomputable def product : List (BindingId × ScopedExpr signature) := [(x, read z), (y, read w)]

/-- The replayed operand is the home definition itself, over home coordinates:
no host variable occurs under the bound successor. -/
theorem bound_eq : bound = .enabledFrom diagonal split := rfl
theorem swapped_eq : swapped = .enabledFrom diagonal swap := rfl
theorem onto_eq : onto = .enabledFrom product split := rfl

private def booleans : Booleans Bool := ⟨true, false, (· = true), rfl, by decide, fun _ _ => false⟩

private noncomputable def interp (ops : DataOperations Bool) : Interpretation Bool signature :=
  ⟨ops, booleans, fun _ _ h => nomatch h⟩

private abbrev S := State Bool

private noncomputable def step (ops : DataOperations Bool) (p : Predicate signature) : Action S :=
  p.toAction (interp ops) (fun _ => false)

private noncomputable def holds (ops : DataOperations Bool) (p : Predicate signature) : StatePred S :=
  p.toStatePred (interp ops) (fun _ => false)

/-- The host-to-home state map of `binds`: the source of `Predicate.enabledFrom`. -/
private noncomputable def homeOf (ops : DataOperations Bool) (binds : List (BindingId × ScopedExpr signature))
    (s : S) : S :=
  substituteState binds (interp ops) (fun _ => false) (fun _ => (Operations.base (interp ops).data).enum []) s

private theorem x_ne_y : x ≠ y := by simp [x, y]
private theorem y_beq_x : (y == x) = false := beq_eq_false_iff_ne.2 x_ne_y.symm
/-- `y_beq_x` with the identities spelled as the lowering quotes them. -/
private theorem y_beq_x' : (BindingId.declared ⟨"EnabledHome", [.unit 0, .member 1]⟩ ==
    BindingId.declared ⟨"EnabledHome", [.unit 0, .member 0]⟩) = false := y_beq_x

private theorem homeOf_diagonal (ops : DataOperations Bool) (s : S) :
    homeOf ops diagonal s x = s z ∧ homeOf ops diagonal s y = s z := by
  simp [homeOf, substituteState, diagonal, read, ScopedExpr.eval, Term.eval, List.lookup, y_beq_x]

private theorem homeOf_product (ops : DataOperations Bool) (s : S) :
    homeOf ops product s x = s z ∧ homeOf ops product s y = s w := by
  simp [homeOf, substituteState, product, read, ScopedExpr.eval, Term.eval, List.lookup, y_beq_x]

private theorem bool_and (p q : Prop) :
    booleans.holds (Logic.and.eval booleans (booleans.ofProp p) (booleans.ofProp q)) ↔ p ∧ q := by
  classical
  by_cases p <;> by_cases q <;> simp_all [Logic.eval, Logic.holds, Booleans.ofProp,
    Booleans.IsBoolean, booleans]

private theorem isBoolean (b : Bool) : booleans.IsBoolean b := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem ofProp_not (b : Bool) : booleans.ofProp (¬booleans.holds b) = !b := by
  cases b <;> simp [Booleans.ofProp, booleans]

private theorem split_iff (ops : DataOperations Bool) (s t : S) :
    step ops split s t ↔ t x = true ∧ t y = false := by
  simp [step, split, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, interp, x, y]
  exact Iff.rfl

private theorem swap_iff (ops : DataOperations Bool) (s t : S) :
    step ops swap s t ↔ t x = s y ∧ t y = !s x := by
  simp [step, swap, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, isBoolean, ofProp_not, interp, x, y]

/-- The reference equation: the successor ranges over the whole home space. -/
theorem bound_iff (ops : DataOperations Bool) (s : S) :
    holds ops bound s ↔ (step ops split).enabled (homeOf ops diagonal s) := by
  rw [bound_eq]
  exact enabledFrom_iff (interp ops) _ split s diagonal

/-- `ENABLED I(z)!Split` is the pullback of `Split` along the diagonal map. -/
theorem pulled_iff (ops : DataOperations Bool) (s : S) :
    holds ops pulled s ↔ ((step ops split).comap (homeOf ops diagonal)).enabled s := by
  have raw : holds ops pulled s ↔ ∃ t : S, t z = true ∧ t z = false := by
    simp [holds, pulled, Predicate.toStatePred, Predicate.toAction, Predicate.actionWith,
      Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, bool_and, interp, z,
      Action.enabled, Booleans.holds_ofProp]
    exact fun t h1 h2 => Bool.noConfusion (h1.symm.trans h2)
  rw [raw]
  simp [Action.comap, Action.enabled, split_iff, homeOf_diagonal]

theorem bound_all (ops : DataOperations Bool) (s : S) : holds ops bound s := by
  rw [bound_iff]
  exact ⟨fun id => decide (id = x), (split_iff ops _ _).2 ⟨by simp, by simp [x_ne_y.symm]⟩⟩

theorem pulled_never (ops : DataOperations Bool) (s : S) : ¬ holds ops pulled s := by
  rw [pulled_iff, Action.enabled_comap_iff]
  rintro ⟨_, h, t, rfl⟩
  have ⟨hx, hy⟩ := (split_iff ops _ _).1 h
  rw [(homeOf_diagonal ops t).1] at hx
  rw [(homeOf_diagonal ops t).2, hx] at hy
  exact Bool.noConfusion hy

/-- The pullback implies the reference reading at every state (`Action.enabled_of_enabled_comap`). -/
theorem pulled_imp_bound (ops : DataOperations Bool) (s : S) (h : holds ops pulled s) : holds ops bound s :=
  (bound_iff ops s).2 (Action.enabled_of_enabled_comap ((pulled_iff ops s).1 h))

/-- The tempting equation `I!(ENABLED A) = ENABLED (I!A)` fails at every state. -/
theorem bound_ne_pulled (ops : DataOperations Bool) (s : S) : holds ops bound s ∧ ¬ holds ops pulled s :=
  ⟨bound_all ops s, pulled_never ops s⟩

/-- Unprimed home variables are substituted at the source: `x' = y /\ y' = ~x`
has the home successor `(z, ~z)` from every host state. -/
theorem swapped_all (ops : DataOperations Bool) (s : S) : holds ops swapped s := by
  rw [swapped_eq]
  refine (enabledFrom_iff (interp ops) _ swap s diagonal).2
    ⟨fun id => if id = x then s z else !s z, (swap_iff ops _ _).2 ?_⟩
  have ⟨hx, hy⟩ := homeOf_diagonal ops s
  simp [homeOf] at hx hy
  simp [hx, hy, x_ne_y.symm]

/-- The pullback `ENABLED I(z)!Swap` needs `z' = z` and `z' = ~z`. -/
theorem swapPulled_never (ops : DataOperations Bool) (s : S) : ¬ holds ops swapPulled s := by
  simp [swapPulled, holds, Predicate.toStatePred, Predicate.toAction, Predicate.actionWith,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, bool_and, isBoolean, ofProp_not,
    interp, Action.enabled, Booleans.holds_ofProp]

/-- The source is not free: `x /= y` reads `z /= z` at the host state. -/
theorem guarded_never (ops : DataOperations Bool) (s : S) : ¬ holds ops guarded s := by
  simp [guarded, holds, Predicate.toStatePred, Predicate.toAction, Predicate.actionWith,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, interp, Action.enabled,
    Booleans.holds_ofProp, substituteState, List.lookup, y_beq_x']
  intro u
  classical
  by_cases h : u x = s z <;> simp_all [x, Logic.eval, Booleans.ofProp, booleans]

/-- With `J`, the replacements are distinct coordinates: both readings hold. -/
theorem onto_all (ops : DataOperations Bool) (s : S) : holds ops onto s ∧ holds ops ontoPulled s := by
  refine ⟨?_, ?_⟩
  · rw [onto_eq]
    exact (enabledFrom_iff (interp ops) _ split s product).2
      ⟨fun id => decide (id = x), (split_iff ops _ _).2 ⟨by simp, by simp [x_ne_y.symm]⟩⟩
  · simp [ontoPulled, holds, Predicate.toStatePred, Predicate.toAction, Predicate.actionWith,
      Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, bool_and, interp, Action.enabled,
      Booleans.holds_ofProp]
    exact ⟨fun id => decide (id = z), by simp [z, booleans], by simp [z, booleans]⟩

open Lean in
run_cmd do
  let declarations := [``Action.enabled_comap_iff, ``Action.enabled_of_enabled_comap,
    ``Action.enabled_comap_iff_of_range, ``Action.enabled_comap_iff_of_surjective,
    ``Action.enabled_comap_diagonal, ``DataElab.Temporal.actionIn_enabledFrom,
    ``DataElab.Temporal.enabledFrom_iff, ``bound_eq, ``swapped_eq, ``onto_eq, ``bound_iff, ``pulled_iff,
    ``bound_all, ``pulled_never, ``pulled_imp_bound, ``bound_ne_pulled, ``swapped_all,
    ``swapPulled_never, ``guarded_never, ``onto_all]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} ENABLED replay declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.EnabledReplay
