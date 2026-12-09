module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! `SF` under INSTANCE replay (Specifying Systems §§16.2.4, 17.8).

`SF_e(A)` is `◇□¬(ENABLED ⟨A⟩_e) ∨ □◇⟨A⟩_e`. As for `WF` (`FairnessReplay.lean`),
instantiation distributes over every operator there except `ENABLED`, which binds
the primed home variables, including those of the subscript. So `I!SF_e(A)` reads
the actual host steps of `⟨I!A⟩_{I!e}` and tests the replayed `I!(ENABLED ⟨A⟩_e)`:
a successor `u` of the *home* space with `A(f s, u)` and `e(u) ≠ e(f s)`. Only
the cadence differs from `WF`: the test must eventually fail forever, not merely
fail infinitely often.

The fixture reads `fairness/StrongHome.tla` through `fairness/StrongHost.tla`.
`I(a) == INSTANCE StrongHome WITH x <- a, y <- a` applied to `z` maps the host
state onto the diagonal `x = y`, which is not surjective; `J` maps `x <- z` and
`y <- w`. The opt-in `strongFairReplay` lowering produces `Form.fairnessFrom .strong`.
`Guarded == x = TRUE /\ Split` is enabled at the image of `z` exactly when `z` is
TRUE, and no host step through `I(z)` takes it: on a behavior where `z` alternates,
the replayed `WF` holds and the replayed `SF` fails. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.StrongFairnessReplay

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

private def parseText (text : String) : IO Surface.Module :=
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

/-- A host module and its instancee, each under its own module name. -/
private def pairOf (hostSource : Surface.Module) (host : ModuleId) (homeSource : Surface.Module)
    (home : ModuleId) : IO CheckedRegistry :=
  IO.ofExcept ((resolveWith .instanceSyntax
    [(host, .parsed hostSource [(home, home)]), (home, .parsed homeSource [])] host).mapError reprStr)

private def pair (hostPath : System.FilePath) (host : ModuleId) (homePath : System.FilePath)
    (home : ModuleId) : IO CheckedRegistry := do
  pairOf (← parseFile hostPath) host (← parseFile homePath) home

private def fixture : IO CheckedRegistry :=
  pair "fairness/StrongHost.tla" "StrongHost" "fairness/StrongHome.tla" "StrongHome"

private def homeRegistry : IO CheckedRegistry := do
  let source ← parseFile "fairness/StrongHome.tla"
  IO.ofExcept ((resolveWith .levelSyntax [("StrongHome", .parsed source [])] "StrongHome").mapError reprStr)

private def bindingOf (registry : CheckedRegistry) (name : String) : IO BindingId := do
  let some binding := (registry.moduleAt registry.root).bind (·.bindingAt (.ident name))
    | throw (IO.userError s!"missing definition {name}")
  return binding.id

private def formulaIn (registry : CheckedRegistry) (name : String) (strongFairReplay := true)
    (weakFairReplay := true) (enabledReplay := false) :
    IO (Except Temporal.Diagnostic (CheckedFormula signature)) := do
  return lowerFormula registry [] signature 64 (← bindingOf registry name) (enabledReplay := enabledReplay)
    (weakFairReplay := weakFairReplay) (strongFairReplay := strongFairReplay)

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

private def scopedType : Lean.Expr :=
  mkApp2 (mkConst ``ScopedExpr) (mkConst ``signature) (mkConst ``Fragment.core)

private def quoteObservation (obs : Observation signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkListLit scopedType (← obs.mapM quoteChecked)

private partial def quotePred : Predicate signature → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteChecked e]
  | .binary op p q => do Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePred p, ← quotePred q]
  | _ => throwError "unexpected fixture predicate"

private def quoteForm : Form signature → Elab.Term.TermElabM Lean.Expr
  | .fairness .strong p obs => do
    Meta.mkAppM ``Form.fairness #[mkConst ``Surface.Fairness.strong, ← quotePred p, ← quoteObservation obs]
  | .fairnessFrom kind p obs binds q homeObs => do
    let kind := match kind with
      | .weak => mkConst ``Surface.Fairness.weak
      | .strong => mkConst ``Surface.Fairness.strong
    let entryType ← Meta.mkAppM ``Prod #[mkConst ``BindingId, scopedType]
    let entries ← binds.mapM fun (id, e) => do Meta.mkAppM ``Prod.mk #[toExpr id, ← quoteChecked e]
    Meta.mkAppM ``Form.fairnessFrom #[kind, ← quotePred p, ← quoteObservation obs,
      ← Meta.mkListLit entryType entries, ← quotePred q, ← quoteObservation homeObs]
  | _ => throwError "unexpected fixture formula"

private def emitHost (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← formulaIn (← fixture) name with
  | .ok formula => quoteForm formula.form
  | .error problem => throwError "{name}: {reprStr problem}"

/-- The substituted action of a pulled-back `SF`: the host's own fairness operand. -/
private def emitPulledAction (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← formulaIn (← fixture) name with
  | .ok formula =>
    let .fairness .strong p _ := formula.form | throwError "{name}: not a host SF"
    quotePred p
  | .error problem => throwError "{name}: {reprStr problem}"

private def emitHome (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match lowerAction (← homeRegistry) [] signature 64 (← bindingOf (← homeRegistry) name) with
  | .ok action => quotePred action.predicate
  | .error problem => throwError "{name}: {reprStr problem}"

/-- A one-definition instancee `Inner` with variable `x`, replayed by `Host` as `I!Out`. -/
private def inline (body : String) : IO CheckedRegistry := do
  pairOf (← parseText "---- MODULE Host ----\nVARIABLE z\nI == INSTANCE Inner WITH x <- z\nResult == I!Out\n====")
    "Host" (← parseText s!"---- MODULE Inner ----\nVARIABLE x\nOut == {body}\n====") "Inner"

end

/-! ## Controls on admission -/

open Lean in
run_cmd do
  let registry ← fixture
  let rejectedAt (name : String) (unit : Nat) (strongFairReplay weakFairReplay enabledReplay : Bool) :
      Elab.Command.CommandElabM Unit := do
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
        formulaIn registry name strongFairReplay weakFairReplay enabledReplay
      | throwError "{name} lowered without both fairness opt-ins"
    unless origin = ⟨"StrongHome", [.unit unit, .body]⟩ do
      throwError "{name}: unexpected replay origin {reprStr origin}"
  -- Level replay checks the whole instancee. Without the SF opt-in it stops at the
  -- first home SF (`Strong`, unit 3), whatever the other opt-ins; without the WF
  -- opt-in, at the home WF (`WeakGuarded`, unit 5). Defaults are unchanged.
  for name in ["Bound", "Pulled", "StrongGuarded", "WeakGuarded", "GuardedPulled", "Onto"] do
    for enabledReplay in [false, true] do
      for weakFairReplay in [false, true] do
        rejectedAt name 3 false weakFairReplay enabledReplay
      rejectedAt name 5 true false enabledReplay
  -- The SF opt-in alone admits an SF-only instancee; the WF one alone does not.
  let strong ← pair "fairness/FairStrongHost.tla" "FairStrongHost" "fairness/FairStrong.tla" "FairStrong"
  let .ok formula ← formulaIn strong "Bound" (weakFairReplay := false)
    | throwError "SF replay was rejected with its opt-in"
  let .fairnessFrom .strong .. := formula.form | throwError "SF replay lowered to another form"
  let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
      formulaIn strong "Bound" (strongFairReplay := false) (enabledReplay := true)
    | throwError "SF replay was admitted with the WF opt-in"
  unless origin = ⟨"FairStrong", [.unit 1, .body]⟩ do
    throwError "unexpected SF replay origin {reprStr origin}"

open Lean in
run_cmd do
  -- The opt-in covers SF only: `\cdot`, `-+->`, `\AA` and a bare ENABLED stay rejected.
  for (dir, host, inner, name) in [("composition", "CompositionHost", "CompositionInner", "Replayed"),
      ("guarantees", "GuaranteeHost", "GuaranteeInner", "Replayed")] do
    let registry ← pair (System.FilePath.mk dir / s!"{host}.tla") host
      (System.FilePath.mk dir / s!"{inner}.tla") inner
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
        formulaIn registry name
      | throwError "{host}: replay was admitted with the SF opt-in"
    unless origin = ⟨inner, [.unit 1, .body]⟩ do
      throwError "{host}: unexpected replay origin {reprStr origin}"
  for body in [r"\AA h : h = x", r"ENABLED (x' = TRUE)"] do
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) ←
        formulaIn (← inline body) "Result"
      | throwError "{body}: replay was admitted with the SF opt-in"
    unless origin = ⟨"Inner", [.unit 1, .body]⟩ do
      throwError "{body}: unexpected replay origin {reprStr origin}"
  -- A replayed SF whose operand contains ENABLED needs that opt-in too. With both, its
  -- bound home copy would nest a replayed ENABLED, which is outside the slice.
  let nested ← inline r"SF_x(x' = TRUE /\ ENABLED (x' = FALSE))"
  let .error (.levels ⟨_, .instanceReplay _ (.unsupported .instanceImplicitBinding)⟩) ←
      formulaIn nested "Result"
    | throwError "ENABLED inside a replayed SF was admitted without its opt-in"
  let .error (.unsupportedFormula _) ← formulaIn nested "Result" (enabledReplay := true)
    | throwError "ENABLED inside a replayed SF was admitted"

/-! ## Parsed denotations -/

private noncomputable def bound : Form signature := by_elab emitHost "Bound"
private noncomputable def pulled : Form signature := by_elab emitHost "Pulled"
private noncomputable def strongGuarded : Form signature := by_elab emitHost "StrongGuarded"
private noncomputable def weakGuarded : Form signature := by_elab emitHost "WeakGuarded"
private noncomputable def guardedPulled : Form signature := by_elab emitHost "GuardedPulled"
private noncomputable def onto : Form signature := by_elab emitHost "Onto"
private noncomputable def ontoPulled : Form signature := by_elab emitHost "OntoPulled"
/-- `I(z)!Split` after substitution: `z' = TRUE /\ z' = FALSE`. -/
private noncomputable def hostSplit : Predicate signature := by_elab emitPulledAction "Pulled"
/-- `I(z)!Guarded` after substitution: `z = TRUE /\ (z' = TRUE /\ z' = FALSE)`. -/
private noncomputable def hostGuarded : Predicate signature := by_elab emitPulledAction "GuardedPulled"
/-- `J!Split` after substitution: `z' = TRUE /\ w' = FALSE`. -/
private noncomputable def ontoSplit : Predicate signature := by_elab emitPulledAction "OntoPulled"
private noncomputable def split : Predicate signature := by_elab emitHome "Split"
private noncomputable def guarded : Predicate signature := by_elab emitHome "Guarded"

private def x : BindingId := .declared ⟨"StrongHome", [.unit 0, .member 0]⟩
private def y : BindingId := .declared ⟨"StrongHome", [.unit 0, .member 1]⟩
private def z : BindingId := .declared ⟨"StrongHost", [.unit 0, .member 0]⟩
private def w : BindingId := .declared ⟨"StrongHost", [.unit 0, .member 1]⟩

private noncomputable def read (id : BindingId) : ScopedExpr signature := ⟨.flexible id, [], rfl⟩

/-- `I(z)` replaces both home variables by `z`; `J` replaces them by `z` and `w`. -/
private noncomputable def diagonal : List (BindingId × ScopedExpr signature) := [(x, read z), (y, read z)]
private noncomputable def product : List (BindingId × ScopedExpr signature) := [(x, read z), (y, read w)]

/-- The replayed SF and the SF of the pullback take the same actual steps; only the
replayed SF tests the home `⟨Split⟩_<<x, y>>` over home coordinates. -/
theorem bound_eq : bound = .fairnessFrom .strong hostSplit [read z, read z] diagonal split [read x, read y] :=
  rfl
theorem pulled_eq : pulled = .fairness .strong hostSplit [read z, read z] := rfl
/-- The replayed SF and WF of `Guarded` have the same steps and test; only the kind differs. -/
theorem strongGuarded_eq :
    strongGuarded = .fairnessFrom .strong hostGuarded [read z, read z] diagonal guarded [read x, read y] :=
  rfl
theorem weakGuarded_eq :
    weakGuarded = .fairnessFrom .weak hostGuarded [read z, read z] diagonal guarded [read x, read y] :=
  rfl
theorem guardedPulled_eq : guardedPulled = .fairness .strong hostGuarded [read z, read z] := rfl
theorem onto_eq : onto = .fairnessFrom .strong ontoSplit [read z, read w] product split [read x, read y] :=
  rfl
theorem ontoPulled_eq : ontoPulled = .fairness .strong ontoSplit [read z, read w] := rfl

private def booleans : Booleans Bool := ⟨true, false, (· = true), rfl, by decide, fun _ _ => false⟩

private noncomputable def interp (ops : DataOperations Bool) : Interpretation Bool signature :=
  ⟨ops, booleans, fun _ _ h => nomatch h⟩

private abbrev S := State Bool

private noncomputable def base (ops : DataOperations Bool) : Witnesses Bool :=
  fun _ => (Operations.base (interp ops).data).enum []

private noncomputable def step (ops : DataOperations Bool) (p : Predicate signature) : Action S :=
  p.toAction (interp ops) (fun _ => false)

private noncomputable def sat (ops : DataOperations Bool) (form : Form signature) : Behavior S → Prop :=
  (form.toFormula (interp ops) (fun _ => false)).Sat

/-- The host-to-home state map of `binds`: the source of the replayed ENABLED test. -/
private noncomputable def homeOf (ops : DataOperations Bool) (binds : List (BindingId × ScopedExpr signature))
    (s : S) : S :=
  substituteState binds (interp ops) (fun _ => false) (base ops) s

private noncomputable def obsOf (ops : DataOperations Bool) (obs : Observation signature) : StateExpr S (List Bool) :=
  obs.evalWith (interp ops) (fun _ => false) (base ops)

private theorem x_ne_y : x ≠ y := by simp [x, y]
private theorem y_beq_x : (y == x) = false := beq_eq_false_iff_ne.2 x_ne_y.symm
private theorem z_ne_w : z ≠ w := by simp [z, w]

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

private theorem split_iff (ops : DataOperations Bool) (s t : S) :
    step ops split s t ↔ t x = true ∧ t y = false := by
  simp [step, split, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, interp, x, y]
  exact Iff.rfl

/-- No host step satisfies the substituted `z' = TRUE /\ z' = FALSE`. -/
private theorem hostSplit_never (ops : DataOperations Bool) (s t : S) : ¬ step ops hostSplit s t := by
  simp [step, hostSplit, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, interp]
  intro h
  rw [h]
  decide

private theorem ontoSplit_iff (ops : DataOperations Bool) (s t : S) :
    step ops ontoSplit s t ↔ t z = true ∧ t w = false := by
  simp [step, ontoSplit, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, interp, z, w]
  exact Iff.rfl

private theorem obs_iff (ops : DataOperations Bool) (ids : List BindingId) (s : S) :
    obsOf ops (ids.map read) s = ids.map s := by
  simp [obsOf, Observation.evalWith, Observation.evalIn, read, ScopedExpr.eval, Term.eval]

/-- The agreement hypotheses of `toFormulaIn_strongFairFrom_of_agree`, discharged for
the parsed actions: the substituted `Split` is the home one read through `homeOf`.
They are proved here, not assumed of the lowering. -/
private theorem hostSplit_agree (ops : DataOperations Bool) :
    hostSplit.actionIn (interp ops) (fun _ => false) (base ops) id =
      (step ops split).comap (homeOf ops diagonal) := by
  funext s t
  apply propext
  change step ops hostSplit s t ↔ step ops split (homeOf ops diagonal s) (homeOf ops diagonal t)
  rw [split_iff, (homeOf_diagonal ops t).1, (homeOf_diagonal ops t).2]
  exact iff_of_false (hostSplit_never ops s t) fun ⟨h1, h2⟩ => Bool.noConfusion (h1.symm.trans h2)

private theorem ontoSplit_agree (ops : DataOperations Bool) :
    ontoSplit.actionIn (interp ops) (fun _ => false) (base ops) id =
      (step ops split).comap (homeOf ops product) := by
  funext s t
  apply propext
  change step ops ontoSplit s t ↔ step ops split (homeOf ops product s) (homeOf ops product t)
  rw [split_iff, ontoSplit_iff, (homeOf_product ops t).1, (homeOf_product ops t).2]

private theorem obs_agree (ops : DataOperations Bool) (binds : List (BindingId × ScopedExpr signature))
    (host home : List BindingId) (h : ∀ s, host.map s = home.map (homeOf ops binds s)) :
    Observation.evalIn (host.map read) (interp ops) (fun _ => false) (base ops) id =
      fun s => obsOf ops (home.map read) (homeOf ops binds s) := by
  funext s
  change obsOf ops (host.map read) s = _
  rw [obs_iff, obs_iff, h]

private theorem diagonal_obs (ops : DataOperations Bool) (s : S) :
    [z, z].map s = [x, y].map (homeOf ops diagonal s) := by
  simp [homeOf_diagonal]

/-- The home `⟨Split⟩_<<x, y>>` is enabled at every image of the diagonal. -/
private theorem diagonal_enabled (ops : DataOperations Bool) (s : S) :
    ((step ops split).angle (obsOf ops [read x, read y])).enabled (homeOf ops diagonal s) := by
  refine ⟨fun id => decide (id = x), (split_iff ops _ _).2 ⟨by simp, by simp [x_ne_y.symm]⟩, ?_⟩
  change ¬ obsOf ops ([x, y].map read) _ = obsOf ops ([x, y].map read) _
  rw [obs_iff, obs_iff]
  simp [x_ne_y.symm, homeOf_diagonal]

/-- `I(z)!Strong` is `Formula.strongFairFrom` along the diagonal: home-space ENABLED test. -/
theorem bound_formula (ops : DataOperations Bool) :
    bound.toFormula (interp ops) (fun _ => false) =
      .strongFairFrom (homeOf ops diagonal) (step ops split) (obsOf ops [read x, read y]) :=
  toFormulaIn_strongFairFrom_of_agree (interp ops) _ hostSplit ([z, z].map read) diagonal split
    ([x, y].map read) (base ops) id (hostSplit_agree ops) (obs_agree ops diagonal _ _ (diagonal_obs ops))

/-- `SF_<<z, z>>(I(z)!Split)` is SF of the pulled-back action: image-only ENABLED test. -/
theorem pulled_formula (ops : DataOperations Bool) :
    pulled.toFormula (interp ops) (fun _ => false) =
      .strongFair ((step ops split).comap (homeOf ops diagonal))
        fun s => obsOf ops [read x, read y] (homeOf ops diagonal s) := by
  change Formula.strongFair (hostSplit.actionIn (interp ops) (fun _ => false) (base ops) id)
    (Observation.evalIn ([z, z].map read) (interp ops) (fun _ => false) (base ops) id) = _
  rw [hostSplit_agree, obs_agree ops diagonal _ _ (diagonal_obs ops)]
  rfl

/-- The reference reading fails on every behavior: the home action is enabled at
every image, so recurrently, but no host step has an image that takes it. -/
theorem bound_never (ops : DataOperations Bool) (σ : Behavior S) : ¬ sat ops bound σ := by
  intro h
  unfold sat at h
  rw [bound_formula] at h
  obtain ⟨j, _, step, _⟩ := (Formula.holds_strongFairFrom _ _ _ σ 0).1 h
    (fun i _ => ⟨i, Nat.le_refl _, diagonal_enabled ops (σ i)⟩) 0 (Nat.le_refl _)
  have ⟨h1, h2⟩ := (split_iff ops _ _).1 step
  rw [(homeOf_diagonal ops _).1] at h1
  rw [(homeOf_diagonal ops _).2, h1] at h2
  exact Bool.noConfusion h2

/-- SF of the pulled-back action holds on every behavior: it is never enabled. -/
theorem pulled_all (ops : DataOperations Bool) (σ : Behavior S) : sat ops pulled σ := by
  unfold sat
  rw [pulled_formula]
  refine (Formula.holds_strongFair _ _ σ 0).2 fun he => ?_
  obtain ⟨_, _, _, step, _⟩ := he 0 (Nat.le_refl _)
  rw [← hostSplit_agree] at step
  exact (hostSplit_never ops _ _ step).elim

/-- The general direction (`Formula.strongFair_comap_of_strongFairFrom`). -/
theorem bound_imp_pulled (ops : DataOperations Bool) (σ : Behavior S) (h : sat ops bound σ) :
    sat ops pulled σ := by
  unfold sat at h ⊢
  rw [bound_formula] at h
  rw [pulled_formula]
  exact Formula.strongFair_comap_of_strongFairFrom h

/-- So `I(z)!SF_<<x, y>>(Split) = SF_<<z, z>>(I(z)!Split)` fails on every behavior. -/
theorem pulled_and_not_bound (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops pulled σ ∧ ¬ sat ops bound σ :=
  ⟨pulled_all ops σ, bound_never ops σ⟩

/-! ## Intermittent enabledness: replayed SF against replayed WF -/

private theorem bool_and3 (p q r : Prop) :
    booleans.holds (Logic.and.eval booleans (booleans.ofProp p)
      (Logic.and.eval booleans (booleans.ofProp q) (booleans.ofProp r))) ↔ p ∧ q ∧ r := by
  classical
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all [Logic.eval, Logic.holds, Booleans.ofProp,
    Booleans.IsBoolean, booleans]

private theorem guarded_iff (ops : DataOperations Bool) (s t : S) :
    step ops guarded s t ↔ s x = true ∧ t x = true ∧ t y = false := by
  simp [step, guarded, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and3, interp, x, y]
  exact Iff.rfl

/-- No host step satisfies the substituted `z = TRUE /\ (z' = TRUE /\ z' = FALSE)`. -/
private theorem hostGuarded_never (ops : DataOperations Bool) (s t : S) : ¬ step ops hostGuarded s t := by
  simp [step, hostGuarded, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and3, interp]
  intro _ h
  rw [h]
  decide

private theorem hostGuarded_agree (ops : DataOperations Bool) :
    hostGuarded.actionIn (interp ops) (fun _ => false) (base ops) id =
      (step ops guarded).comap (homeOf ops diagonal) := by
  funext s t
  apply propext
  change step ops hostGuarded s t ↔ step ops guarded (homeOf ops diagonal s) (homeOf ops diagonal t)
  rw [guarded_iff, (homeOf_diagonal ops t).1, (homeOf_diagonal ops t).2]
  exact iff_of_false (hostGuarded_never ops s t) fun ⟨_, h1, h2⟩ => Bool.noConfusion (h1.symm.trans h2)

/-- No home `Guarded` step joins two images of the diagonal. -/
private theorem guarded_diagonal_never (ops : DataOperations Bool) (s t : S) :
    ¬ step ops guarded (homeOf ops diagonal s) (homeOf ops diagonal t) := fun h => by
  have ⟨_, h1, h2⟩ := (guarded_iff ops _ _).1 h
  rw [(homeOf_diagonal ops _).1] at h1
  rw [(homeOf_diagonal ops _).2, h1] at h2
  exact Bool.noConfusion h2

/-- The replayed test of `Guarded`: the bound successor `(TRUE, FALSE)` exists exactly
when the image's `x`, that is `z`, is TRUE. -/
theorem guarded_enabled_iff (ops : DataOperations Bool) (s : S) :
    ((step ops guarded).angle (obsOf ops [read x, read y])).enabled (homeOf ops diagonal s) ↔
      s z = true := by
  constructor
  · rintro ⟨u, hu, _⟩
    have ⟨hx, _⟩ := (guarded_iff ops _ _).1 hu
    rwa [(homeOf_diagonal ops s).1] at hx
  · intro hz
    refine ⟨fun id => decide (id = x), (guarded_iff ops _ _).2
      ⟨by rw [(homeOf_diagonal ops s).1, hz], by simp, by simp [x_ne_y.symm]⟩, ?_⟩
    change ¬ obsOf ops ([x, y].map read) _ = obsOf ops ([x, y].map read) _
    rw [obs_iff, obs_iff]
    simp [x_ne_y.symm, homeOf_diagonal]

theorem strongGuarded_formula (ops : DataOperations Bool) :
    strongGuarded.toFormula (interp ops) (fun _ => false) =
      .strongFairFrom (homeOf ops diagonal) (step ops guarded) (obsOf ops [read x, read y]) :=
  toFormulaIn_strongFairFrom_of_agree (interp ops) _ hostGuarded ([z, z].map read) diagonal guarded
    ([x, y].map read) (base ops) id (hostGuarded_agree ops) (obs_agree ops diagonal _ _ (diagonal_obs ops))

theorem weakGuarded_formula (ops : DataOperations Bool) :
    weakGuarded.toFormula (interp ops) (fun _ => false) =
      .weakFairFrom (homeOf ops diagonal) (step ops guarded) (obsOf ops [read x, read y]) :=
  toFormulaIn_weakFairFrom_of_agree (interp ops) _ hostGuarded ([z, z].map read) diagonal guarded
    ([x, y].map read) (base ops) id (hostGuarded_agree ops) (obs_agree ops diagonal _ _ (diagonal_obs ops))

/-- With no counted step, the replayed SF holds exactly when its test eventually
fails forever: `I(z)!SF_<<x, y>>(Guarded)` iff `<>[](z = FALSE)`. -/
theorem strongGuarded_iff (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops strongGuarded σ ↔ ∃ i, ∀ j, i ≤ j → σ j z = false := by
  unfold sat Formula.Sat
  rw [strongGuarded_formula, Formula.holds_strongFairFrom]
  simp only [guarded_enabled_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    obtain ⟨j, _, step, _⟩ := h (fun i _ => Classical.byContradiction fun hi => hne ⟨i, fun j hj => by
      cases hz : σ j z
      · rfl
      · exact (hi ⟨j, hj, hz⟩).elim⟩) 0 (Nat.zero_le _)
    exact guarded_diagonal_never ops _ _ step
  · rintro ⟨i, hi⟩ he
    obtain ⟨j, hj, hz⟩ := he i (Nat.zero_le _)
    rw [hi j hj] at hz
    exact Bool.noConfusion hz

/-- With the same steps and test, the replayed WF holds exactly when its test fails
infinitely often: `I(z)!WF_<<x, y>>(Guarded)` iff `[]<>(z = FALSE)`. -/
theorem weakGuarded_iff (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops weakGuarded σ ↔ ∀ i, ∃ j, i ≤ j ∧ σ j z = false := by
  unfold sat Formula.Sat
  rw [weakGuarded_formula, Formula.holds_weakFairFrom]
  simp only [guarded_enabled_iff]
  constructor
  · intro h i
    apply Classical.byContradiction
    intro hne
    obtain ⟨j, _, step, _⟩ := h ⟨i, Nat.zero_le _, fun j hj => by
      cases hz : σ j z
      · exact (hne ⟨j, hj, hz⟩).elim
      · rfl⟩ i (Nat.zero_le _)
    exact guarded_diagonal_never ops _ _ step
  · rintro h ⟨i, _, he⟩
    obtain ⟨j, hj, hz⟩ := h i
    rw [he j hj] at hz
    exact Bool.noConfusion hz

/-- SF of the pulled-back `Guarded` holds on every behavior: it is never enabled. -/
theorem guardedPulled_all (ops : DataOperations Bool) (σ : Behavior S) : sat ops guardedPulled σ := by
  have formula : guardedPulled.toFormula (interp ops) (fun _ => false) =
      .strongFair ((step ops guarded).comap (homeOf ops diagonal))
        fun s => obsOf ops [read x, read y] (homeOf ops diagonal s) := by
    change Formula.strongFair (hostGuarded.actionIn (interp ops) (fun _ => false) (base ops) id)
      (Observation.evalIn ([z, z].map read) (interp ops) (fun _ => false) (base ops) id) = _
    rw [hostGuarded_agree, obs_agree ops diagonal _ _ (diagonal_obs ops)]
    rfl
  unfold sat
  rw [formula]
  refine (Formula.holds_strongFair _ _ σ 0).2 fun he => ?_
  obtain ⟨_, _, _, step, _⟩ := he 0 (Nat.le_refl _)
  exact (guarded_diagonal_never ops _ _ step).elim

/-- `z` (and `w`) alternate, starting TRUE. -/
def alternating : Behavior S := fun n _ => n % 2 == 0

/-- On `alternating`, the replayed test of `Guarded` succeeds infinitely often and fails
infinitely often, and no actual step is a counted `⟨I(z)!Guarded⟩_<<z, z>>` step. -/
theorem alternating_intermittent (ops : DataOperations Bool) :
    (∀ i, ∃ j, i ≤ j ∧
      ((step ops guarded).angle (obsOf ops [read x, read y])).enabled (homeOf ops diagonal (alternating j))) ∧
    (∀ i, ∃ j, i ≤ j ∧
      ¬ ((step ops guarded).angle (obsOf ops [read x, read y])).enabled (homeOf ops diagonal (alternating j))) ∧
    ∀ n, ¬ step ops hostGuarded (alternating n) (alternating (n + 1)) := by
  simp only [guarded_enabled_iff]
  refine ⟨fun i => ⟨2 * i, by omega, ?_⟩, fun i => ⟨2 * i + 1, by omega, ?_⟩,
    fun n => hostGuarded_never ops _ _⟩ <;> simp [alternating] <;> omega

/-- The separation: on `alternating`, the replayed WF of `Guarded` holds and the
replayed SF fails, though both share their steps and their test. -/
theorem weak_and_not_strong (ops : DataOperations Bool) :
    sat ops weakGuarded alternating ∧ ¬ sat ops strongGuarded alternating := by
  refine ⟨(weakGuarded_iff ops _).2 fun i => ⟨2 * i + 1, by omega, ?_⟩, fun h => ?_⟩
  · simp [alternating]
  · obtain ⟨i, hi⟩ := (strongGuarded_iff ops _).1 h
    have := hi (2 * i) (by omega)
    simp [alternating] at this

/-- The general direction (`Formula.strongFairFrom_implies_weakFairFrom`). -/
theorem strongGuarded_imp_weakGuarded (ops : DataOperations Bool) (σ : Behavior S)
    (h : sat ops strongGuarded σ) : sat ops weakGuarded σ := by
  unfold sat at h ⊢
  rw [strongGuarded_formula] at h
  rw [weakGuarded_formula]
  exact Formula.strongFairFrom_implies_weakFairFrom h

/-- With `J` the readings agree on every behavior (`Formula.strongFairFrom_iff_of_range`,
whose range law is shared with WF). -/
theorem onto_iff (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops onto σ ↔ sat ops ontoPulled σ := by
  have product_obs (s : S) : [z, w].map s = [x, y].map (homeOf ops product s) := by
    simp [homeOf_product]
  have bound : onto.toFormula (interp ops) (fun _ => false) =
      .strongFairFrom (homeOf ops product) (step ops split) (obsOf ops [read x, read y]) :=
    toFormulaIn_strongFairFrom_of_agree (interp ops) _ ontoSplit ([z, w].map read) product split
      ([x, y].map read) (base ops) id (ontoSplit_agree ops) (obs_agree ops product _ _ product_obs)
  have pulled : ontoPulled.toFormula (interp ops) (fun _ => false) =
      .strongFair ((step ops split).comap (homeOf ops product))
        fun s => obsOf ops [read x, read y] (homeOf ops product s) := by
    change Formula.strongFair (ontoSplit.actionIn (interp ops) (fun _ => false) (base ops) id)
      (Observation.evalIn ([z, w].map read) (interp ops) (fun _ => false) (base ops) id) = _
    rw [ontoSplit_agree, obs_agree ops product _ _ product_obs]
    rfl
  unfold sat
  rw [bound, pulled]
  refine Formula.strongFairFrom_iff_of_range (fun s u ⟨hu, moved⟩ => ?_) σ 0
  refine ⟨fun id => if id = z then true else if id = w then false else s id, ?_, ?_⟩
  · rw [split_iff, (homeOf_product ops _).1, (homeOf_product ops _).2]
    simp [z_ne_w.symm]
  · have ⟨hx, hy⟩ := (split_iff ops _ _).1 hu
    change ¬ obsOf ops ([x, y].map read) _ = obsOf ops ([x, y].map read) _ at moved ⊢
    rw [obs_iff, obs_iff] at moved ⊢
    simpa [hx, hy, homeOf_product, z_ne_w.symm] using moved

open Lean in
run_cmd do
  let declarations := [``Formula.strongFair_eq_strongFairWhen, ``Formula.holds_strongFairWhen,
    ``Formula.strongFairWhen_implies_weakFairWhen, ``Formula.strongFairFrom_id,
    ``Formula.holds_strongFairFrom, ``Formula.strongFairFrom_implies_weakFairFrom,
    ``Formula.strongFair_comap, ``Formula.strongFair_comap_of_strongFairFrom,
    ``Formula.weakFairFrom_eq_of_range, ``Formula.strongFairFrom_eq_of_range,
    ``Formula.strongFairFrom_iff_of_range, ``Formula.strongFairFrom_iff_of_surjective,
    ``DataElab.Temporal.toFormulaIn_fairnessFrom, ``DataElab.Temporal.toFormulaIn_strongFairFrom,
    ``DataElab.Temporal.toFormulaIn_fairnessFrom_of_agree,
    ``DataElab.Temporal.toFormulaIn_strongFairFrom_of_agree,
    ``bound_eq, ``pulled_eq, ``strongGuarded_eq, ``weakGuarded_eq, ``guardedPulled_eq, ``onto_eq,
    ``ontoPulled_eq, ``bound_formula, ``pulled_formula, ``bound_never, ``pulled_all, ``bound_imp_pulled,
    ``pulled_and_not_bound, ``guarded_enabled_iff, ``strongGuarded_formula, ``weakGuarded_formula,
    ``strongGuarded_iff, ``weakGuarded_iff, ``guardedPulled_all, ``alternating_intermittent,
    ``weak_and_not_strong, ``strongGuarded_imp_weakGuarded, ``onto_iff]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} SF replay declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.StrongFairnessReplay
