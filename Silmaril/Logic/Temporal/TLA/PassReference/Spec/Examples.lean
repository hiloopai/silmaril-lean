module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Silmaril.Logic.Temporal.TLA.Thms
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean

/-! # A certified compiled safety specification on a parsed protocol, with controls

The client is a tiny rollback protocol:

```
---- MODULE Rollback ----
CONSTANTS Clean, Dirty
VARIABLES mode, cur, saved
Init == mode = Clean /\ cur = saved
Write == mode' = Dirty /\ saved' = saved
Commit == mode = Dirty /\ mode' = Clean /\ saved' = cur /\ cur' = cur
Rollback == mode = Dirty /\ mode' = Clean /\ cur' = saved /\ saved' = saved
Next == Write \/ Commit \/ Rollback
Spec == Init /\ [][Next]_<<mode, cur, saved>>
====
```

`Write` leaves `cur'` unconstrained. A second client, `Narrow`, is the same
module with the subscript `<<mode, cur>>`.

* **Compiled** (at elaboration time): `Surface.Parser.parseModule`,
  `Resolution.resolveWith .levelSyntax` and `PassReference.lowerSpecCertified`
  run on the source text. The compiled `lowerFormula` output of `Spec` is
  checked against the input the compiled certificate selected from the
  registry. `by_elab` quotes that certificate's input (the `Spec` input, the
  `Init` and `Next` identities, the subscript and the module's definitions)
  and the compiled form.
* **Kernel**: the quoted input certifies the quoted form (`decide`), its parts
  are read from its `Spec` body (`decide`), and `SpecInput.certifies_toFormula`
  makes the compiled formula the reference `safety` formula in every
  interpretation. Its meaning, the invariant `mode = Clean => cur = saved`
  under `Clean # Dirty`, and the separation of the two subscripts follow from
  the general theorems and the Core rules.
* **Controls** (kernel): wrong tuple, changed binding, priming and stuttering
  mutations of the input or of the compiled form are rejected, and the two
  clients' certificates do not cross. **Compiled controls**: unsupported spec
  shapes lower as before and get no certificate.

The kernel does not see the source text, the parser, the resolver, the level
check or the compiled lowering. It checks the quoted outputs, and the general
theorems hold for any input. -/

namespace Silmaril.Logic.Temporal.TLA.PassReference.SpecExamples

open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

private def noPrimitives : ExternalSignature := fun _ => none

/-! ## Compiled reading -/

meta section

open Lean Elab Term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Resolution.Site
deriving instance ToExpr for Resolution.BindingId
deriving instance ToExpr for Resolution.BindingKind
deriving instance ToExpr for Resolution.Slot
deriving instance ToExpr for Resolution.Binding
deriving instance ToExpr for Resolution.ReferenceRole
deriving instance ToExpr for Resolution.Reference
deriving instance ToExpr for DataElab.Logic
deriving instance ToExpr for PassReference.Shape

private def surface (name : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ name)) args

private def emptyList (type : Lean.Name) : Lean.Expr :=
  mkApp (mkConst ``List.nil [0]) (mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ type))

/-- Quote a parsed expression of the fixture. Any other form is an error. -/
private partial def quoteSurface : Surface.Expr → TermElabM Lean.Expr
  | .ref (.operator (.ident spelling)) [] [] =>
    return surface `Expr.ref #[surface `RefHead.operator #[surface `OperatorName.ident #[toExpr spelling]],
      emptyList `OpArg, emptyList `Selector]
  | .postfix .prime operand =>
    return surface `Expr.postfix #[surface `PostfixOp.prime #[], ← quoteSurface operand]
  | .prefix .negation operand =>
    return surface `Expr.prefix #[surface `PrefixOp.negation #[], ← quoteSurface operand]
  | .prefix .always operand =>
    return surface `Expr.prefix #[surface `PrefixOp.always #[], ← quoteSurface operand]
  | .infix (.symbol spelling) left right =>
    return surface `Expr.infix #[surface `InfixOp.symbol #[toExpr spelling], ← quoteSurface left,
      ← quoteSurface right]
  | .action .square body subscript =>
    return surface `Expr.action #[surface `ActionBracket.square #[], ← quoteSurface body,
      ← quoteSurface subscript]
  | .tuple items => do
    let items ← items.mapM quoteSurface
    return surface `Expr.tuple #[← Meta.mkListLit (mkConst ``Surface.Expr) items]
  | expr => throwError "parsed expression outside the fixture: {reprStr expr}"

private def quoteInput (input : Input) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``Input.mk) #[toExpr input.home, ← quoteSurface input.body,
    toExpr input.references, toExpr input.bindings]

private def quoteSpecInput (input : SpecInput) : TermElabM Lean.Expr := do
  let entry := fun ((id, home, body) : BindingId × Site × Surface.Expr) => do
    let body ← quoteSurface body
    Meta.mkAppM ``Prod.mk #[toExpr id, ← Meta.mkAppM ``Prod.mk #[toExpr home, body]]
  let definitions ← input.definitions.mapM entry
  let type ← Meta.mkAppM ``Prod #[mkConst ``BindingId,
    ← Meta.mkAppM ``Prod #[mkConst ``Site, mkConst ``Surface.Expr]]
  return mkAppN (mkConst ``SpecInput.mk) #[← quoteInput input.spec, toExpr input.init, toExpr input.next,
    toExpr input.subscript, ← Meta.mkListLit type definitions]

private def signature : ExternalSignature := fun _ => none

private def node (ctor : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (Lean.mkConst ctor) (#[Lean.mkConst ``noPrimitives, Lean.mkConst ``Fragment.core] ++ args)

private partial def quoteTerm : Term signature → TermElabM Lean.Expr
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .boolean value => return node ``Term.boolean #[toExpr value]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .not operand => return node ``Term.not #[← quoteTerm operand]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic op left right => return node ``Term.logic #[toExpr op, ← quoteTerm left, ← quoteTerm right]
  | term => throwError "unexpected lowered fixture term {reprStr term}"

private def quoteScoped (e : DataElab.Temporal.ScopedExpr signature) : TermElabM Lean.Expr := do
  return node ``DataElab.Temporal.ScopedExpr.mk #[← quoteTerm e.term, toExpr e.slots,
    ← Meta.mkEqRefl (toExpr true)]

private partial def quotePredicate : DataElab.Temporal.Predicate signature → TermElabM Lean.Expr
  | .data e => return node ``DataElab.Temporal.Predicate.data #[← quoteScoped e]
  | .neg p => return node ``DataElab.Temporal.Predicate.neg #[← quotePredicate p]
  | .binary op p q =>
    return node ``DataElab.Temporal.Predicate.binary #[toExpr op, ← quotePredicate p, ← quotePredicate q]
  | _ => throwError "unexpected lowered fixture predicate"

private def quoteForm : DataElab.Temporal.Form signature → TermElabM Lean.Expr
  | .binary op (.state p) (.alwaysBracket q observation) => do
    let observation ← observation.mapM quoteScoped
    let scopedType := mkApp2 (mkConst ``DataElab.Temporal.ScopedExpr) (mkConst ``noPrimitives)
      (mkConst ``Fragment.core)
    return node ``DataElab.Temporal.Form.binary #[toExpr op,
      node ``DataElab.Temporal.Form.state #[← quotePredicate p],
      node ``DataElab.Temporal.Form.alwaysBracket #[← quotePredicate q, ← Meta.mkListLit scopedType observation]]
  | _ => throwError "unexpected lowered fixture form"

private def rollbackSource (subscript : String) (spec : String := "Init /\\ [][Next]_" ++ subscript) :
    String :=
  "---- MODULE Rollback ----\nCONSTANTS Clean, Dirty\nVARIABLES mode, cur, saved\n" ++
    "Init == mode = Clean /\\ cur = saved\n" ++
    "Write == mode' = Dirty /\\ saved' = saved\n" ++
    "Commit == mode = Dirty /\\ mode' = Clean /\\ saved' = cur /\\ cur' = cur\n" ++
    "Rollback == mode = Dirty /\\ mode' = Clean /\\ cur' = saved /\\ saved' = saved\n" ++
    "Next == Write \\/ Commit \\/ Rollback\n" ++
    "Spec == " ++ spec ++ "\n====\n"

/-- `(key, source, unit of Spec)` for each certified fixture. -/
private def fixtures : List (String × String × Nat) :=
  [("rollback", rollbackSource "<<mode, cur, saved>>", 7),
   ("narrow", rollbackSource "<<mode, cur>>", 7)]

private def compiled (text : String) (unit : Nat) :
    Except String (Except DataElab.Temporal.Diagnostic Bool ×
      Except DataElab.Temporal.Diagnostic ((registry : CheckedRegistry) × (id : BindingId) ×
        DataElab.Temporal.CheckedFormula signature × Option (CertifiedSpec registry signature id))) := do
  let module ← (Surface.Parser.parseModule text).mapError reprStr
  let registry ← (resolveWith .levelSyntax [("rb", .parsed module [])] "rb").mapError reprStr
  let id : BindingId := .declared ⟨"rb", [.unit unit]⟩
  return ((DataElab.Temporal.lowerFormula registry [] signature 64 id).map fun _ => true,
    (lowerSpecCertified registry [] signature 64 id).map fun (formula, certificate) =>
      ⟨registry, id, formula, certificate⟩)

private def certified (key : String) :
    TermElabM ((registry : CheckedRegistry) × (id : BindingId) × CertifiedSpec registry signature id) := do
  let some (text, unit) := fixtures.lookup key | throwError "unknown fixture {key}"
  match compiled text unit with
  | .error message => throwError "{key}: {message}"
  | .ok (_, .error diagnostic) => throwError "lower {key}: {reprStr diagnostic}"
  | .ok (_, .ok ⟨_, _, _, none⟩) => throwError "no certificate for {key}"
  | .ok (_, .ok ⟨registry, id, _, some certificate⟩) => return ⟨registry, id, certificate⟩

private def emitInput (key : String) : TermElabM Lean.Expr := do
  let ⟨_, _, certificate⟩ ← certified key
  quoteSpecInput certificate.input

private def emitForm (key : String) : TermElabM Lean.Expr := do
  let ⟨_, _, certificate⟩ ← certified key
  quoteForm certificate.formula.form

/-- Quote the rollback form with one mutation. `unprime` drops the prime of
`Write`'s first leaf, `resite` moves that prime's site, `unobserve` empties
the observation and `unbox` replaces the bracket by `[]` of the step as a state
predicate. -/
private def emitMutated (mutation : String) : TermElabM Lean.Expr := do
  let ⟨_, _, certificate⟩ ← certified "rollback"
  let .binary op (.state init) (.alwaysBracket next observation) := certificate.formula.form
    | throwError "unexpected rollback form"
  let rec firstLeaf : DataElab.Temporal.Predicate signature → TermElabM Lean.Expr
    | .data e => do
      let term ← match mutation, e.term with
        | "unprime", .eq negated (.prime _ operand) right => pure (.eq negated operand right)
        | "resite", .eq negated (.prime site operand) right =>
          pure (.eq negated (.prime (site.child .body) operand) right)
        | _, _ => throwError "unexpected first leaf"
      return node ``DataElab.Temporal.Predicate.data #[node ``DataElab.Temporal.ScopedExpr.mk
        #[← quoteTerm term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]]
    | .binary op p q => do
      return node ``DataElab.Temporal.Predicate.binary #[toExpr op, ← firstLeaf p, ← quotePredicate q]
    | _ => throwError "unexpected predicate"
  let scopedType := mkApp2 (mkConst ``DataElab.Temporal.ScopedExpr) (mkConst ``noPrimitives)
    (mkConst ``Fragment.core)
  let initForm := node ``DataElab.Temporal.Form.state #[← quotePredicate init]
  let bracket := fun next observation =>
    node ``DataElab.Temporal.Form.alwaysBracket #[next, observation]
  let observed ← Meta.mkListLit scopedType (← observation.mapM quoteScoped)
  let right ← match mutation with
    | "unprime" | "resite" => pure (bracket (← firstLeaf next) observed)
    | "unobserve" => pure (bracket (← quotePredicate next) (← Meta.mkListLit scopedType []))
    | "unbox" => pure (node ``DataElab.Temporal.Form.always
        #[node ``DataElab.Temporal.Form.state #[← quotePredicate next]])
    | _ => throwError "unknown mutation {mutation}"
  return node ``DataElab.Temporal.Form.binary #[toExpr op, initForm, right]

/-- The compiled lowering succeeds exactly as `lowerFormula` does and carries
no certificate. -/
private def uncertified (text : String) (unit : Nat) : Bool :=
  match compiled text unit with
  | .ok (.ok true, .ok ⟨_, _, _, none⟩) => true
  | _ => false

end

/-! ## Compiled controls: the certificate binds the resolved parts; defaults are kept -/

-- The compiled certificate records `Init`, `Next` and the three subscript components.
#guard match compiled (rollbackSource "<<mode, cur, saved>>") 7 with
  | .ok (.ok true, .ok ⟨_, _, _, some certificate⟩) =>
    certificate.input.init == .declared ⟨"rb", [.unit 2]⟩ &&
      certificate.input.next == .declared ⟨"rb", [.unit 6]⟩ &&
      certificate.input.subscript.length == 3 && certificate.input.definitions.length == 6
  | _ => false

-- A named subscript tuple is outside the core data fragment: the compiled
-- diagnostic is unchanged and no certificate is issued.
#guard match compiled ((rollbackSource "vars").replace "Spec ==" "vars == <<mode, cur, saved>>\nSpec ==") 8 with
  | .ok (.error d, .error d') =>
    d == d' && match d with
      | .data ⟨_, .unsupported .tuple⟩ => true
      | _ => false
  | _ => false

-- Other spec shapes lower as before and get no certificate.
#guard uncertified (rollbackSource "" "[][Next]_<<mode, cur, saved>> /\\ Init") 7
#guard uncertified (rollbackSource "" "/\\ Init\n        /\\ [][Next]_<<mode, cur, saved>>") 7
#guard uncertified (rollbackSource "" "Init /\\ [][Next]_<<mode, cur, saved>> /\\ WF_<<mode>>(Next)") 7
#guard uncertified (rollbackSource "" "Init /\\ [](mode = Clean => cur = saved)") 7
-- The box over an inline action rather than a definition name.
#guard uncertified (rollbackSource "" "Init /\\ [][Write \\/ Rollback]_<<mode, cur, saved>>") 7

/-! ## Quoted compiled outputs -/

private noncomputable def rollbackInput : SpecInput := by_elab emitInput "rollback"
private noncomputable def rollbackForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "rollback"
private noncomputable def narrowInput : SpecInput := by_elab emitInput "narrow"
private noncomputable def narrowForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "narrow"

theorem rollback_certified : rollbackInput.certifies rollbackForm = true := by decide
theorem narrow_certified : narrowInput.certifies narrowForm = true := by decide

private def unit (index : Nat) : BindingId := .declared ⟨"rb", [.unit index]⟩
private def member (unit index : Nat) : BindingId := .declared ⟨"rb", [.unit unit, .member index]⟩

/-- The kernel reads the `Init` and `Next` identities and the subscript from
the quoted `Spec` body and its reference table. -/
theorem rollback_parts : SpecInput.parts rollbackInput.spec =
    some (rollbackInput.init, rollbackInput.next, rollbackInput.subscript) ∧
    rollbackInput.init = unit 2 ∧ rollbackInput.next = unit 6 ∧ rollbackInput.subscript.length = 3 := by
  decide
theorem narrow_parts : SpecInput.parts narrowInput.spec =
    some (narrowInput.init, narrowInput.next, narrowInput.subscript) ∧
    narrowInput.subscript.length = 2 := by
  decide

/-! ## Meaning, derived from the general theorem -/

private def clean : BindingId := member 0 0
private def dirty : BindingId := member 0 1
private def mode : BindingId := member 1 0
private def cur : BindingId := member 1 1
private def saved : BindingId := member 1 2

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (ρ : BindingId → V)

private theorem distinct (B : Booleans V) : B.trueValue ≠ B.falseValue :=
  fun h => B.not_holds_false (h ▸ B.holds_true)

private theorem eval_ofProp (B : Booleans V) (op : Logic) (p q : Prop) :
    op.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (op.holds p q) := by
  classical
  have := distinct B
  cases op <;> by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, B.holds_true,
      B.not_holds_false, this, this.symm]

/-- The reference meanings, as `SpecInput.denoteParts` computes them. -/
private noncomputable def initMeaning (B : Booleans V) : Meaning V := fun current _ =>
  Logic.and.eval B (B.ofProp (current mode = ρ clean)) (B.ofProp (current cur = current saved))

private noncomputable def nextMeaning (B : Booleans V) : Meaning V := fun current next =>
  Logic.or.eval B
    (Logic.or.eval B
      (Logic.and.eval B (B.ofProp (next mode = ρ dirty)) (B.ofProp (next saved = current saved)))
      (Logic.and.eval B
        (Logic.and.eval B
          (Logic.and.eval B (B.ofProp (current mode = ρ dirty)) (B.ofProp (next mode = ρ clean)))
          (B.ofProp (next saved = current cur)))
        (B.ofProp (next cur = current cur))))
    (Logic.and.eval B
      (Logic.and.eval B
        (Logic.and.eval B (B.ofProp (current mode = ρ dirty)) (B.ofProp (next mode = ρ clean)))
        (B.ofProp (next cur = current saved)))
      (B.ofProp (next saved = current saved)))

private def read (id : BindingId) : Meaning V := fun current _ => current id

/-- The compiled formula is the reference safety formula, by the general theorem. -/
private theorem formula_of_certified {input : SpecInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    (parts : input.denoteParts I.booleans ρ = some (init, next, observation)) :
    form.toFormula I ρ = safety I.booleans init next observation := by
  obtain ⟨init', next', observation', parts', equal⟩ := SpecInput.certifies_toFormula I ρ certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem rollback_formula : rollbackForm.toFormula I ρ =
    safety I.booleans (initMeaning ρ I.booleans) (nextMeaning ρ I.booleans) [read mode, read cur, read saved] :=
  formula_of_certified I ρ rollback_certified rfl

theorem narrow_formula : narrowForm.toFormula I ρ =
    safety I.booleans (initMeaning ρ I.booleans) (nextMeaning ρ I.booleans) [read mode, read cur] :=
  formula_of_certified I ρ narrow_certified rfl

/-- One step of `Next`, as propositions. -/
def NextStep (s t : BindingId → V) : Prop :=
  (t mode = ρ dirty ∧ t saved = s saved) ∨
    (((s mode = ρ dirty ∧ t mode = ρ clean) ∧ t saved = s cur) ∧ t cur = s cur) ∨
    (((s mode = ρ dirty ∧ t mode = ρ clean) ∧ t cur = s saved) ∧ t saved = s saved)

private theorem holds_next (s t : BindingId → V) :
    I.booleans.holds (nextMeaning ρ I.booleans s t) ↔ NextStep ρ s t := by
  simp only [nextMeaning, eval_ofProp, Booleans.holds_ofProp, Logic.holds, NextStep, or_assoc]

private theorem holds_init (s : BindingId → V) :
    I.booleans.holds (initMeaning ρ I.booleans s s) ↔ s mode = ρ clean ∧ s cur = s saved := by
  simp only [initMeaning, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- `Spec` of `Rollback` holds exactly when `Init` holds initially and every
step is a `Next` step or keeps `mode`, `cur` and `saved`. -/
theorem rollback_sat_iff (σ : Behavior (BindingId → V)) :
    (rollbackForm.toFormula I ρ).Sat σ ↔
      (σ 0 mode = ρ clean ∧ σ 0 cur = σ 0 saved) ∧ ∀ j, NextStep ρ (σ j) (σ (j + 1)) ∨
        (σ (j + 1) mode = σ j mode ∧ σ (j + 1) cur = σ j cur ∧ σ (j + 1) saved = σ j saved) := by
  rw [rollback_formula, safety_sat_iff, holds_init]
  simp only [holds_next, read, List.map_cons, List.map_nil, List.cons.injEq, and_true]

/-- With the narrow subscript, a step may change `saved` alone. -/
theorem narrow_sat_iff (σ : Behavior (BindingId → V)) :
    (narrowForm.toFormula I ρ).Sat σ ↔
      (σ 0 mode = ρ clean ∧ σ 0 cur = σ 0 saved) ∧ ∀ j, NextStep ρ (σ j) (σ (j + 1)) ∨
        (σ (j + 1) mode = σ j mode ∧ σ (j + 1) cur = σ j cur) := by
  rw [narrow_formula, safety_sat_iff, holds_init]
  simp only [holds_next, read, List.map_cons, List.map_nil, List.cons.injEq, and_true]

/-- The protocol invariant, by the Core invariance rule on the reference
formula: whenever `Clean # Dirty`, a clean state has `cur = saved`. -/
theorem rollback_invariant (distinct : ρ clean ≠ ρ dirty) :
    (rollbackForm.toFormula I ρ).Entails (.always (.state fun s => s mode = ρ clean → s cur = s saved)) := by
  rw [rollback_formula]
  refine safety_invariant (fun s h _ => ((holds_init I ρ s).mp h).2) ?_
  intro s t inv step clean'
  rcases step with step | step
  · rcases (holds_next I ρ s t).mp step with ⟨h, _⟩ | ⟨⟨⟨_, _⟩, hs⟩, hc⟩ | ⟨⟨⟨_, _⟩, hc⟩, hs⟩
    · exact absurd (clean'.symm.trans h) distinct
    · rw [hs, hc]
    · rw [hs, hc]
  · simp only [Action.unchanged, Action.prime, Action.current, read, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at step
    obtain ⟨hm, hc, hs⟩ := step
    rw [hc, hs]
    exact inv (hm ▸ clean')

/-- Control (wrong tuple): from a clean state, a step that changes only
`saved` satisfies the narrow spec and violates the rollback spec and its
invariant. -/
theorem narrow_separates (distinct : ρ clean ≠ ρ dirty) (s t : BindingId → V)
    (initial : s mode = ρ clean ∧ s cur = s saved) (kept : t mode = s mode ∧ t cur = s cur)
    (changed : t saved ≠ s saved) :
    let σ : Behavior (BindingId → V) := fun j => if j = 0 then s else t
    (narrowForm.toFormula I ρ).Sat σ ∧ ¬ (rollbackForm.toFormula I ρ).Sat σ ∧
      ¬ (t mode = ρ clean → t cur = t saved) := by
  intro σ
  have notNext : ¬ NextStep ρ s t := by
    rintro (⟨h, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨⟨h, _⟩, _⟩, _⟩)
    · exact distinct (initial.1.symm.trans (kept.1.symm.trans h))
    · exact distinct (initial.1.symm.trans h)
    · exact distinct (initial.1.symm.trans h)
  refine ⟨(narrow_sat_iff I ρ σ).mpr ⟨initial, fun j => .inr ?_⟩, fun h => ?_, fun h => ?_⟩
  · cases j <;> simp [σ, kept]
  · have := ((rollback_sat_iff I ρ σ).mp h).2 0
    simp only [σ, ↓reduceIte, Nat.add_one_ne_zero] at this
    rcases this with step | ⟨_, _, hs⟩
    · exact notNext step
    · exact changed hs
  · exact changed (by rw [← h (kept.1.trans initial.1), kept.2, initial.2])

/-- Control (stuttering): repeating an `Init` state forever satisfies `Spec`,
although no step is a `Next` step; the compiled formula is stuttering
invariant. -/
theorem rollback_stutter (s : BindingId → V) (initial : s mode = ρ clean ∧ s cur = s saved) :
    (rollbackForm.toFormula I ρ).Sat fun _ => s :=
  (rollback_sat_iff I ρ _).mpr ⟨initial, fun _ => .inr ⟨rfl, rfl, rfl⟩⟩

theorem rollback_stutterInvariant : StutterInvariant (rollbackForm.toFormula I ρ).Sat :=
  Formula.sat_stutterInvariant _

end Meaning

/-! ## Controls: the certificate binds parts, bindings, priming and the subscript -/

/-- Retarget the reference at `path` to `id`. -/
private def retarget (path : Path) (id : BindingId) (input : SpecInput) : SpecInput :=
  { input with spec := { input.spec with references := input.spec.references.map fun (at_, reference) =>
      if at_ = path then (at_, { reference with target := id }) else (at_, reference) } }

/-- Changed binding: `Init` and `Next` swapped, or `Init` read as `Next`. -/
example : { rollbackInput with init := unit 6, next := unit 2 }.certifies rollbackForm = false := by decide
example : { rollbackInput with init := unit 6 }.certifies rollbackForm = false := by decide
/-- Changed binding: `Init`'s `saved` read as `cur`, the subscript's `saved`
read as `cur`, or `Write`'s body replaced by `Rollback`'s. -/
example : (retarget [.unit 2, .body, .operand 1, .operand 1] cur rollbackInput).certifies rollbackForm =
    false := by decide
example : (retarget [.unit 7, .body, .operand 1, .operand 0, .operand 1, .operand 2] cur
    rollbackInput).certifies rollbackForm = false := by decide
example : { rollbackInput with definitions := rollbackInput.definitions.map fun (id, entry) =>
    (if id = unit 3 then unit 5 else if id = unit 5 then unit 3 else id, entry) }.certifies rollbackForm =
    false := by decide

/-- Changed binding in the `Spec` body: `/\` resolved as `\lor`, `[]` resolved
as `<>`, or `Init` resolved as `Next`, read different parts or none. -/
example : SpecInput.parts (retarget [.unit 7, .body] (.builtin (.symbol .infix "\\lor"))
    rollbackInput).spec = none := by decide
example : SpecInput.parts (retarget [.unit 7, .body, .operand 1] (.builtin (.symbol .prefix "<>"))
    rollbackInput).spec = none := by decide
example : SpecInput.parts (retarget [.unit 7, .body, .operand 0] (unit 6) rollbackInput).spec =
    some (unit 6, unit 6, rollbackInput.subscript) := by decide

/-- Wrong tuple: the two certificates do not cross, and a dropped or
reordered subscript component is rejected. -/
example : rollbackInput.certifies narrowForm = false := by decide
example : narrowInput.certifies rollbackForm = false := by decide
example : { rollbackInput with subscript := rollbackInput.subscript.reverse }.certifies rollbackForm = false := by
  decide

private noncomputable def unprimed : DataElab.Temporal.Form noPrimitives := by_elab emitMutated "unprime"
private noncomputable def resited : DataElab.Temporal.Form noPrimitives := by_elab emitMutated "resite"
private noncomputable def unobserved : DataElab.Temporal.Form noPrimitives := by_elab emitMutated "unobserve"
private noncomputable def unboxed : DataElab.Temporal.Form noPrimitives := by_elab emitMutated "unbox"

/-- Priming: `Write`'s `mode' = Dirty` with the prime removed, or with the
prime's site moved, is rejected. -/
example : rollbackInput.certifies unprimed = false := by decide
example : rollbackInput.certifies resited = false := by decide
/-- Stuttering: an empty observation, which makes every step a stutter step,
and a plain `[]Next` without the bracket are rejected. -/
example : rollbackInput.certifies unobserved = false := by decide
example : rollbackInput.certifies unboxed = false := by decide

/-! ## Audit -/

open Lean in
run_cmd do
  let declarations := [``Input.checkPredicate_denote, ``SpecInput.checkDefinition_denote,
    ``SpecInput.certifies_toFormula, ``CertifiedSpec.toFormula_eq, ``CertifiedSpec.sat_stutterInvariant,
    ``lowerSpecCertified_fst, ``safety_sat_iff, ``safety_sat_iff_spec, ``safety_invariant,
    ``rollback_certified, ``narrow_certified, ``rollback_parts, ``narrow_parts, ``rollback_formula,
    ``narrow_formula, ``rollback_sat_iff, ``narrow_sat_iff, ``rollback_invariant, ``narrow_separates,
    ``rollback_stutter, ``rollback_stutterInvariant]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- Each client's formula goes through the general theorem.
  let env ← getEnv
  let some info := env.find? ``formula_of_certified | throwError "missing formula_of_certified"
  unless info.getUsedConstantsAsSet.contains ``SpecInput.certifies_toFormula do
    throwError "formula_of_certified does not use SpecInput.certifies_toFormula"
  for root in [``rollback_formula, ``narrow_formula] do
    let some info := env.find? root | throwError "missing {root}"
    unless info.getUsedConstantsAsSet.contains ``formula_of_certified do
      throwError "{root} does not use formula_of_certified"

end Silmaril.Logic.Temporal.TLA.PassReference.SpecExamples
