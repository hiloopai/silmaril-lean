module

import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote
meta import Lean

/-! # Fairness of a binary action call: `WF_phase(move(a, b))`

**Provenance.** This is an **authored regression, not Quint output**. The pinned
`ServiceCycle.tla` bytes (checked by `SHA256SUMS`) are left as they are; the
test appends, after the pinned `strong`, a binary definition (unit 10) and a
temporal definition (unit 11), typed the way the exporter types definitions:

```
move(p, q) == phase = p /\ phase' := q
both == safe /\ WF_phase(move(1, 3))
```

The appended source was checked only by the repository's parser and resolver,
not by SANY or Apalache. No parser, resolver or exporter proof is claimed.

* **Compiled.** The parser, `resolveWith .levelSyntax`, the unchanged
  `lowerFormula` and the `FairApply` check run on the bytes. `by_elab` quotes
  the certificate's input and form.
* **Kernel.** The kernel decides `certifies`, reads the call's callee, its two
  actuals and their sites from the quoted body, and derives each formula from
  the general theorems. Swapping the actuals, `move(1, 3)` against
  `move(3, 1)`, changes which behavior is fair. The actual
  `LET q == 1 IN q` binds the name of the callee's second parameter in the
  caller; the instantiation is capture-free and simultaneous, so the call means
  `move(1, 3)`.
-/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA

namespace ServiceCycleApply

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open Surface (Expr ModuleUnit)

meta section

open Lean Elab Term

private def text : String := include_str "ServiceCycle.tla"

/-- The pinned `strong` line, after which the authored units are appended. -/
private def strongLine : String := "strong == safe /\\ SF_phase(service)\n"

/-- The authored binary callee (unit 10). -/
private def moveLine : String := "move(p, q) == phase = p /\\ phase' := q"

/-- The exact export bytes with an authored definition `callee` of type `type`
(unit 10) and `both == body` (unit 11) appended after the pinned `strong`. -/
private def withCall (callee body : String) (type : String := "((Int, Int) => Bool)") : String :=
  text.replace strongLine (strongLine ++ "\n(*\n  @type: " ++ type ++ ";\n*)\n" ++ callee ++
    "\n(*\n  @type: (() => Bool);\n*)\nboth == " ++ body ++ "\n")

/-- A bulleted conjunction list, one item per line. -/
private def bulleted (items : List String) : String :=
  String.join (items.map fun item => "\n  /\\ " ++ item)

/-- Parse, resolve and run the certified compiled infix lowering of unit 11. -/
private def certifiedApply (body : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFairApply checked signature (.declared ⟨"ServiceCycle", [.unit 11]⟩)) := do
  let .ok module := Surface.Parser.parseModule (withCall moveLine body) | throwError "parse failed"
  match Quint.lowerFairApplyCertified signature "ServiceCycle" module 11 with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

/-- Parse, resolve and run the certified compiled bulleted lowering of unit 11. -/
private def certifiedApplyBullets (items : List String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFairApplyBullets checked signature (.declared ⟨"ServiceCycle", [.unit 11]⟩)) := do
  let .ok module := Surface.Parser.parseModule (withCall moveLine (bulleted items)) | throwError "parse failed"
  match Quint.lowerFairApplyBulletsCertified signature "ServiceCycle" module 11 with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitInput (body : String) : TermElabM Lean.Expr := do
  quoteFairApplyInput (← certifiedApply body).2.input

private def emitForm (body : String) : TermElabM Lean.Expr := do
  quoteFairClausesForm 1 (← certifiedApply body).2.formula.form

private def emitBulletsInput (items : List String) : TermElabM Lean.Expr := do
  quoteFairApplyInput (← certifiedApplyBullets items).2.input

private def emitBulletsForm (items : List String) : TermElabM Lean.Expr := do
  quoteFairBulletsForm (items.length - 1) (← certifiedApplyBullets items).2.formula.form

/-- The certificate APIs a status check runs. -/
private inductive Api where
  | apply | applyBullets | calls

/-- Lower unit 11 through `api`, with `callee` (unit 10) and `both == body`
(unit 11) appended: `some true` with a certificate, `some false` without,
`none` if parsing, resolution or lowering fails. -/
private def status (callee body : String) (api : Api := .apply) (type : String := "((Int, Int) => Bool)") :
    Option Bool := do
  let .ok module := Surface.Parser.parseModule (withCall callee body type) | none
  match api with
  | .apply =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairApplyCertified signature "ServiceCycle" module 11 | none
    return certificate.isSome
  | .applyBullets =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairApplyBulletsCertified signature "ServiceCycle" module 11 | none
    return certificate.isSome
  | .calls =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairCallsCertified signature "ServiceCycle" module 11 | none
    return certificate.isSome

end

/-! ## Compiled controls -/

private def ref (name : String) : Expr := .ref (.operator (.ident name)) [] []
private def bin (op : String) (left right : Expr) : Expr := .infix (.symbol op) left right
private def lit (n : Nat) : Expr := .literal (.natural n)
/-- The parsed call `name(actuals)`. -/
private def call (name : String) (actuals : List Expr) : Expr :=
  .ref (.operator (.ident name)) (actuals.map .expr) []

-- The edit applies, and the parser reads the appended units as the authored trees.
#guard withCall moveLine "safe" != text
#guard match Surface.Parser.parseModule (withCall moveLine "safe /\\ WF_phase(move(LET q == 1 IN q, 3))") with
  | .ok parsed => SurfaceSExp.encodeModuleText { parsed with units := parsed.units.drop 10 } ==
      SurfaceSExp.encodeModuleText { parsed with units := [
        .definition (.operator .ordinary (.ident "move" [.ident "p" 0, .ident "q" 0])
          (bin "/\\" (bin "=" (ref "phase") (ref "p")) (bin ":=" (.postfix .prime (ref "phase")) (ref "q")))),
        .definition (.operator .ordinary (.ident "both" []) (bin "/\\" (ref "safe") (.fairness .weak (ref "phase")
          (call "move" [.letIn [.definition (.operator .ordinary (.ident "q" []) (lit 1))] (ref "q"), lit 3]))))] }
  | .error _ => false

-- Both orders of the literals, a caller `LET` named like the callee's parameter, state actuals
-- (a name, a Boolean equation), `SF`, a mixed chain and the bulleted layout are certified.
#guard status moveLine "safe /\\ WF_phase(move(1, 3))" == some true
#guard status moveLine "safe /\\ WF_phase(move(3, 1))" == some true
#guard status moveLine "safe /\\ WF_phase(move(LET q == 1 IN q, 3))" == some true
#guard status moveLine "safe /\\ WF_phase(move(LET q == 3 IN q, LET p == 1 IN p))" == some true
#guard status moveLine "safe /\\ WF_phase(move(phase, 3))" == some true
#guard status moveLine "safe /\\ WF_phase(move(1 = 1, 3))" == some true
#guard status moveLine "safe /\\ SF_phase(move(3, 1))" == some true
#guard status moveLine "safe /\\ WF_phase(step) /\\ SF_phase(move(1, 3))" == some true
#guard status moveLine (bulleted ["safe", "WF_phase(move(1, 3))", "SF_phase(move(3, 1))"]) .applyBullets ==
  some true
-- The two layouts do not cross.
#guard status moveLine (bulleted ["safe", "WF_phase(move(1, 3))"]) == some false
#guard status moveLine "safe /\\ WF_phase(move(1, 3))" .applyBullets == some false
-- The unary API rejects the binary call; a unary call is also certified here.
#guard status moveLine "safe /\\ WF_phase(move(1, 3))" .calls == some false
#guard status "move(p) == phase = p /\\ phase' := 3" "safe /\\ WF_phase(move(1))" (type := "((Int) => Bool)") ==
  some true
-- Exact arity: a call with one or three arguments does not resolve.
#guard status moveLine "safe /\\ WF_phase(move(1))" == none
#guard status moveLine "safe /\\ WF_phase(move(1, 3, 2))" == none
-- A primed actual is not state-level.
#guard status moveLine "safe /\\ WF_phase(move(phase', 3))" == some false
#guard status moveLine "safe /\\ WF_phase(move(1, phase'))" == some false
-- The callee's body may call no other definition, so it is not recursive.
#guard status "move(p, q) == phase = p /\\ service" "safe /\\ WF_phase(move(1, 3))" == some false
-- An operator parameter: the higher-order call lowers and gets no certificate.
#guard status "move(F(_), q) == F(q) /\\ phase' := q" "safe /\\ WF_phase(move(LAMBDA x: phase = x, 3))" ==
  some false
-- Shadowing inside the callee is a resolver error: a parameter named like the
-- variable, or a `LET` in the body that rebinds a parameter.
#guard status "move(p, phase) == phase = p" "safe /\\ WF_phase(move(1, 3))" == none
#guard status "move(p, q) == LET p == q IN phase = p /\\ phase' := q" "safe /\\ WF_phase(move(1, 3))" == none
-- `Safe` must be leftmost.
#guard status moveLine "WF_phase(move(1, 3)) /\\ safe" == some false

/-! ## Quoted compiled outputs -/

private noncomputable def oneThreeInput : FairApplyInput := by_elab emitInput "safe /\\ WF_phase(move(1, 3))"
private noncomputable def oneThreeForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "safe /\\ WF_phase(move(1, 3))"
private noncomputable def threeOneInput : FairApplyInput := by_elab emitInput "safe /\\ WF_phase(move(3, 1))"
private noncomputable def threeOneForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "safe /\\ WF_phase(move(3, 1))"
private noncomputable def shadowInput : FairApplyInput :=
  by_elab emitInput "safe /\\ WF_phase(move(LET q == 1 IN q, 3))"
private noncomputable def shadowForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "safe /\\ WF_phase(move(LET q == 1 IN q, 3))"
private noncomputable def phaseInput : FairApplyInput := by_elab emitInput "safe /\\ WF_phase(move(phase, 3))"
private noncomputable def phaseForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "safe /\\ WF_phase(move(phase, 3))"
private noncomputable def mixedInput : FairApplyInput :=
  by_elab emitBulletsInput ["safe", "WF_phase(move(1, 3))", "SF_phase(move(3, 1))"]
private noncomputable def mixedForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitBulletsForm ["safe", "WF_phase(move(1, 3))", "SF_phase(move(3, 1))"]

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def phaseId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
/-- The home of `move`. -/
private def moveHome : Site := ⟨root, [.unit 10]⟩
/-- The call's site in `both == safe /\ WF_phase(move(a, b))`, and its actuals'. -/
private def callSite : Site := ⟨root, [.unit 11, .body, .operand 1, .operand 1]⟩
private def arg (index : Nat) : Site := callSite.child (.argument index)

-- As in ServiceCycle, let the enclosing declaration's kernel check reduce
-- each closed certificate. Avoid reducing it first in the elaborator or
-- checking it synchronously in a separate auxiliary lemma.
local macro "certDecide" : tactic => `(tactic| run_tac
  Lean.Elab.Tactic.closeMainGoalUsing `certDecide fun goal _ => do
    Lean.Meta.mkDecideProof (← Lean.instantiateMVars goal))

theorem oneThree_certified : oneThreeInput.certifies oneThreeForm = true := by certDecide
theorem threeOne_certified : threeOneInput.certifies threeOneForm = true := by certDecide
theorem shadow_certified : shadowInput.certifies shadowForm = true := by certDecide
theorem phase_certified : phaseInput.certifies phaseForm = true := by certDecide
theorem mixed_certified : mixedInput.certifiesBullets mixedForm = true := by certDecide

/-- The kernel reads the call from the quoted body: `Safe` is `safe` (unit 6),
the one recorded callee is `move` (unit 10) with two parameters, and each
clause is a call of it with its two actuals at `.argument 0` and
`.argument 1`. The unary reader rejects the binary call. In the bulleted list
the calls are items 1 and 2. -/
theorem call_parts :
    oneThreeInput.safe = unit 6 ∧
    oneThreeInput.callees.map (fun entry => (entry.1, entry.2.1, entry.2.2.1)) = [(unit 10, moveHome, 2)] ∧
    oneThreeInput.clauses.map (·.action) = [.call (unit 10) [(arg 0, .numeral 1), (arg 1, .numeral 3)]] ∧
    threeOneInput.clauses.map (·.action) = [.call (unit 10) [(arg 0, .numeral 3), (arg 1, .numeral 1)]] ∧
    shadowInput.clauses.map (·.action) =
      [.call (unit 10) [(arg 0, .letIn (.numeral 1) .name), (arg 1, .numeral 3)]] ∧
    phaseInput.clauses.map (·.action) = [.call (unit 10) [(arg 0, .name), (arg 1, .numeral 3)]] ∧
    (FairCallsInput.parts oneThreeInput.spec).isNone ∧
    mixedInput.clauses.map (·.action) =
      [.call (unit 10) [(arg 0, .numeral 1), (arg 1, .numeral 3)],
        .call (unit 10) [(⟨root, [.unit 11, .body, .operand 2, .operand 1, .argument 0]⟩, .numeral 3),
          (⟨root, [.unit 11, .body, .operand 2, .operand 1, .argument 1]⟩, .numeral 1)]] := by
  certDecide

/-- Parameters and shadowing, read from the resolver's table: in `move`'s body
`p` and `q` are its parameters 0 and 1; in the caller's actual
`LET q == 1 IN q`, `q` is the caller's `LET` binder, not `move`'s `q`. -/
theorem callee_tree :
    oneThreeInput.spec.target [.unit 10, .body, .operand 0, .operand 1] = some (parameterId moveHome 0) ∧
    oneThreeInput.spec.target [.unit 10, .body, .operand 1, .operand 1] = some (parameterId moveHome 1) ∧
    shadowInput.spec.target ((arg 0).child .body).path = some (.declared ((arg 0).child (.letDecl 0))) ∧
    (.declared ((arg 0).child (.letDecl 0)) : BindingId) ≠ parameterId moveHome 1 := by
  certDecide

/-! ## Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

/-- `move`'s body with its parameters read as `p` and `q`. -/
private noncomputable def moveWith (B : Booleans V) (p q : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B (B.ofProp (current phaseId = p current next))
    (B.ofProp (next phaseId = q current next))

private noncomputable def numeral (ops : DataOperations V) (n : Nat) : Meaning V := fun _ _ => ops.numeral n

private def read : Meaning V := fun current _ => current phaseId

/-- Each call means `move`'s body with both parameters bound at once: the
general `denoteCall`, computed by `rfl`. The shadowing actual means `1`. -/
theorem call_meanings :
    oneThreeInput.denoteAction I.data I.booleans rigid
        (.call (unit 10) [(arg 0, .numeral 1), (arg 1, .numeral 3)]) =
      some (moveWith I.booleans (numeral I.data 1) (numeral I.data 3)) ∧
    threeOneInput.denoteAction I.data I.booleans rigid
        (.call (unit 10) [(arg 0, .numeral 3), (arg 1, .numeral 1)]) =
      some (moveWith I.booleans (numeral I.data 3) (numeral I.data 1)) ∧
    shadowInput.denoteAction I.data I.booleans rigid
        (.call (unit 10) [(arg 0, .letIn (.numeral 1) .name), (arg 1, .numeral 3)]) =
      some (moveWith I.booleans (numeral I.data 1) (numeral I.data 3)) ∧
    phaseInput.denoteAction I.data I.booleans rigid (.call (unit 10) [(arg 0, .name), (arg 1, .numeral 3)]) =
      some (moveWith I.booleans read (numeral I.data 3)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The argument vector, by the general theorems: the actuals of the
shadowing call mean `[1, 3]`, and in the call environment parameter `j` of
`move` reads the `j`-th of them. -/
theorem shadow_vector :
    shadowInput.spec.denoteArguments I.data I.booleans rigid
        [(arg 0, .letIn (.numeral 1) .name), (arg 1, .numeral 3)] =
      some [numeral I.data 1, numeral I.data 3] ∧
    (bindParameters moveHome 0 [numeral I.data 1, numeral I.data 3]).lookup (parameterId moveHome 0) =
      some (numeral I.data 1) ∧
    (bindParameters moveHome 0 [numeral I.data 1, numeral I.data 3]).lookup (parameterId moveHome 1) =
      some (numeral I.data 3) :=
  ⟨rfl, bindParameters_lookup moveHome 0 _ 0, bindParameters_lookup moveHome 0 _ 1⟩

/-- The state actual `phase` is a state function, by the general `denoteCall_state`. -/
theorem phase_call_state : ∃ functions : List ((BindingId → V) → V),
    phaseInput.spec.denoteArguments I.data I.booleans rigid [(arg 0, .name), (arg 1, .numeral 3)] =
      some (functions.map fun f current _ => f current) ∧
    phaseInput.denoteCallWith I.data I.booleans rigid (unit 10) (functions.map fun f current _ => f current) =
      some (moveWith I.booleans read (numeral I.data 3)) :=
  FairApplyInput.denoteCall_state rigid (input := phaseInput) (callee := unit 10)
    (arguments := [(arg 0, .name), (arg 1, .numeral 3)]) rfl

private noncomputable def isPhase (ops : DataOperations V) (B : Booleans V) (s : BindingId → V) (n : Nat) : V :=
  B.ofProp (s phaseId = ops.numeral n)

/-- The reference meanings of `safe`'s parts, as `SpecInput.denoteParts` computes them. -/
private noncomputable def initMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current _ => isPhase ops B current 0

private noncomputable def nextMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next =>
    Logic.or.eval B
      (Logic.or.eval B
        (Logic.or.eval B
          (Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 1))
          (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 2)))
        (Logic.and.eval B (Logic.or.eval B (isPhase ops B current 2) (isPhase ops B current 3))
          (isPhase ops B next 1)))
      (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 3))

private theorem formula_of_certified {input : FairApplyInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    {clauses : List (FairMeaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses)) :
    form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨_, _, _, _, parts', equal⟩ := FairApplyInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

/-- `safe /\ WF_phase(move(a, b))` with the actuals' meanings `p` and `q`. -/
private noncomputable def moveSpec (p q : Meaning V) : Formula (BindingId → V) :=
  fairClausesSpec I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
    [⟨.weak, moveWith I.booleans p q, [read]⟩]

theorem oneThree_formula : oneThreeForm.toFormula I rigid = moveSpec I (numeral I.data 1) (numeral I.data 3) :=
  formula_of_certified I rigid oneThree_certified rfl
theorem threeOne_formula : threeOneForm.toFormula I rigid = moveSpec I (numeral I.data 3) (numeral I.data 1) :=
  formula_of_certified I rigid threeOne_certified rfl
theorem phase_formula : phaseForm.toFormula I rigid = moveSpec I read (numeral I.data 3) :=
  formula_of_certified I rigid phase_certified rfl

/-- **Capture-free instantiation.** The actual `LET q == 1 IN q` names the
callee's second parameter, yet the certified formula is exactly that of
`move(1, 3)`, although the compiled forms are checked separately. -/
theorem shadow_eq_oneThree : shadowForm.toFormula I rigid = oneThreeForm.toFormula I rigid := by
  rw [oneThree_formula, formula_of_certified I rigid shadow_certified rfl]
  rfl

/-- The bulleted list is `fairBulletsSpec` of both orders. -/
theorem mixed_formula : mixedForm.toFormula I rigid =
    fairBulletsSpec I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      [⟨.weak, moveWith I.booleans (numeral I.data 1) (numeral I.data 3), [read]⟩,
        ⟨.strong, moveWith I.booleans (numeral I.data 3) (numeral I.data 1), [read]⟩] := by
  obtain ⟨_, _, _, _, parts, equal⟩ := FairApplyInput.certifiesBullets_toFormula I rigid mixed_certified
  have : mixedInput.denoteParts I.data I.booleans rigid = some (initMeaning I.data I.booleans,
      nextMeaning I.data I.booleans, [read],
      [⟨.weak, moveWith I.booleans (numeral I.data 1) (numeral I.data 3), [read]⟩,
        ⟨.strong, moveWith I.booleans (numeral I.data 3) (numeral I.data 1), [read]⟩]) := rfl
  rw [this] at parts
  cases parts
  exact equal

/-! ### Swapping the actuals changes which behavior is fair -/

/-- The phases of `ServiceCycle`. -/
inductive Phase where
  | start | ready | bypass | served

def Phase.index : Phase → Nat
  | .start => 0
  | .ready => 1
  | .bypass => 2
  | .served => 3

/-- Each phase, as the valuation whose `phase` is its numeral. -/
noncomputable def encode (p : Phase) : BindingId → V := fun _ => I.data.numeral p.index

/-- `start`, then `ready` forever. -/
def readyStuck : Behavior Phase := fun j => if j = 0 then .start else .ready

/-- `start`, `ready`, then `served` forever. -/
def servedStuck : Behavior Phase := fun j => if j = 0 then .start else if j = 1 then .ready else .served

private theorem holds_isPhase (s : BindingId → V) (n : Nat) :
    I.booleans.holds (isPhase I.data I.booleans s n) ↔ s phaseId = I.data.numeral n :=
  Booleans.holds_ofProp _ _

private theorem holds_next (s t : BindingId → V) :
    I.booleans.holds (nextMeaning I.data I.booleans s t) ↔
      (((s phaseId = I.data.numeral 0 ∧ t phaseId = I.data.numeral 1) ∨
          (s phaseId = I.data.numeral 1 ∧ t phaseId = I.data.numeral 2)) ∨
        ((s phaseId = I.data.numeral 2 ∨ s phaseId = I.data.numeral 3) ∧ t phaseId = I.data.numeral 1)) ∨
      (s phaseId = I.data.numeral 1 ∧ t phaseId = I.data.numeral 3) := by
  simp only [nextMeaning, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

private theorem holds_move (p q : Meaning V) (s t : BindingId → V) :
    I.booleans.holds (moveWith I.booleans p q s t) ↔ s phaseId = p s t ∧ t phaseId = q s t := by
  simp only [moveWith, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

private theorem moveSpec_sat_iff (p q : Meaning V) (σ : Behavior (BindingId → V)) :
    (moveSpec I p q).Sat σ ↔
      (safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]).Sat σ ∧
      ((∃ i, ∀ j, i ≤ j → fairEnabled I.booleans (moveWith I.booleans p q) [read] (σ j)) →
        ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans (moveWith I.booleans p q) [read] (σ j) (σ (j + 1))) := by
  rw [moveSpec, fairClausesSpec_sat_iff]
  simp only [List.mem_singleton, forall_eq, fairPremise]

/-- `move(a, b)` with literal actuals is enabled at an encoded phase exactly
when the phase has index `a` and `a ≠ b`. -/
private theorem move_enabled (distinct : Function.Injective I.data.numeral) (a b : Nat) (p : Phase) :
    fairEnabled I.booleans (moveWith I.booleans (numeral I.data a) (numeral I.data b)) [read] (encode I p) ↔
      p.index = a ∧ a ≠ b := by
  constructor
  · rintro ⟨t, step, ne⟩
    rw [holds_move] at step
    have index : p.index = a := distinct step.1
    refine ⟨index, fun same => ne ?_⟩
    simp only [subscriptValue, read, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [step.2]
    show I.data.numeral b = I.data.numeral p.index
    rw [index, same]
  · rintro ⟨rfl, ne⟩
    let target : Phase := match b with | 0 => .start | 1 => .ready | 2 => .bypass | _ => .served
    refine ⟨fun _ => I.data.numeral b, (holds_move I _ _ _ _).mpr ⟨rfl, rfl⟩, fun h => ?_⟩
    simp only [subscriptValue, read, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ne (distinct h).symm

/-- The stepping-free tail: no `⟨A⟩_phase` step between equal states. -/
private theorem no_step {action : Meaning V} {s : BindingId → V} : ¬ fairStep I.booleans action [read] s s :=
  fun h => h.2 rfl

private theorem safe_readyStuck :
    (safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]).Sat
      (readyStuck.map (encode I)) := by
  rw [safety_sat_iff]
  refine ⟨(holds_isPhase I _ 0).mpr rfl, fun j => ?_⟩
  rcases j with _ | j
  · exact .inl ((holds_next I _ _).mpr (.inl (.inl (.inl ⟨rfl, rfl⟩))))
  · exact .inr (by simp [Behavior.map, readyStuck, read])

private theorem safe_servedStuck :
    (safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]).Sat
      (servedStuck.map (encode I)) := by
  rw [safety_sat_iff]
  refine ⟨(holds_isPhase I _ 0).mpr rfl, fun j => ?_⟩
  rcases j with _ | _ | j
  · exact .inl ((holds_next I _ _).mpr (.inl (.inl (.inl ⟨rfl, rfl⟩))))
  · exact .inl ((holds_next I _ _).mpr (.inr ⟨rfl, rfl⟩))
  · exact .inr (by simp [Behavior.map, servedStuck, read])

/-- **Swapping the actuals changes which behavior is fair.** Both behaviors
are safe. Staying `ready` violates `WF_phase(move(1, 3))` (enabled, never
taken) and satisfies `WF_phase(move(3, 1))` (never enabled there); staying
`served` does the opposite. -/
theorem swap_changes_fairness (distinct : Function.Injective I.data.numeral) :
    (¬ (oneThreeForm.toFormula I rigid).Sat (readyStuck.map (encode I)) ∧
      (threeOneForm.toFormula I rigid).Sat (readyStuck.map (encode I))) ∧
    ((oneThreeForm.toFormula I rigid).Sat (servedStuck.map (encode I)) ∧
      ¬ (threeOneForm.toFormula I rigid).Sat (servedStuck.map (encode I))) := by
  have readyStay : ∀ j, 1 ≤ j → readyStuck j = .ready := fun j hj => by
    simp [readyStuck, show j ≠ 0 by omega]
  have servedStay : ∀ j, 2 ≤ j → servedStuck j = .served := fun j hj => by
    simp [servedStuck, show j ≠ 0 by omega, show j ≠ 1 by omega]
  rw [oneThree_formula, threeOne_formula, moveSpec_sat_iff, moveSpec_sat_iff, moveSpec_sat_iff,
    moveSpec_sat_iff]
  refine ⟨⟨fun ⟨_, fair⟩ => ?_, safe_readyStuck I, fun ⟨i, enabled⟩ => ?_⟩,
    ⟨safe_servedStuck I, fun ⟨i, enabled⟩ => ?_⟩, fun ⟨_, fair⟩ => ?_⟩
  · obtain ⟨j, hj, step⟩ := fair ⟨1, fun j hj => by
      simp only [Behavior.map, readyStay j hj]
      exact (move_enabled I distinct 1 3 .ready).mpr ⟨rfl, by decide⟩⟩ 1
    simp only [Behavior.map, readyStay j hj, readyStay (j + 1) (by omega)] at step
    exact no_step I step
  · have := enabled (max i 1) (Nat.le_max_left _ _)
    simp only [Behavior.map, readyStay _ (Nat.le_max_right _ _)] at this
    exact absurd ((move_enabled I distinct 3 1 .ready).mp this).1 (by decide)
  · have := enabled (max i 2) (Nat.le_max_left _ _)
    simp only [Behavior.map, servedStay _ (Nat.le_max_right _ _)] at this
    exact absurd ((move_enabled I distinct 1 3 .served).mp this).1 (by decide)
  · obtain ⟨j, hj, step⟩ := fair ⟨2, fun j hj => by
      simp only [Behavior.map, servedStay j hj]
      exact (move_enabled I distinct 3 1 .served).mpr ⟨rfl, by decide⟩⟩ 2
    simp only [Behavior.map, servedStay j hj, servedStay (j + 1) (by omega)] at step
    exact no_step I step

end Meaning

/-! ## Kernel controls: the call is bound to its callee, its home, its arity and each actual's position -/

/-- The input with one reference retargeted. -/
private def retargetRef (path : Path) (id : BindingId) (input : FairApplyInput) : FairApplyInput :=
  { input with spec := { input.spec with references := input.spec.references.map fun (p, reference) =>
      if p = path then (p, { reference with target := id }) else (p, reference) } }

/-- The input with its clauses' actions replaced. -/
private def withAction (input : FairApplyInput) (action : FairApplyAction) : FairApplyInput :=
  { input with clauses := input.clauses.map fun clause => { clause with action } }

/-- The input with each recorded callee edited. -/
private def withCallees (input : FairApplyInput)
    (edit : BindingId × Site × Nat × Surface.Expr → BindingId × Site × Nat × Surface.Expr) : FairApplyInput :=
  { input with callees := input.callees.map edit }

/-- Swapping the actuals: the two certificates do not cross, and recording
`move(1, 3)`'s actuals in the other order is rejected. A literal lowers to the
same term at any site, so for the state actual the site is the control: the
name `phase` recorded at the literal's site `.argument 1` is rejected. -/
example : oneThreeInput.certifies threeOneForm = false ∧ threeOneInput.certifies oneThreeForm = false ∧
    (withAction oneThreeInput (.call (unit 10) [(arg 0, .numeral 3), (arg 1, .numeral 1)])).certifies
      oneThreeForm = false ∧
    (withAction phaseInput (.call (unit 10) [(arg 1, .name), (arg 0, .numeral 3)])).certifies
      phaseForm = false ∧
    oneThreeInput.certifies phaseForm = false ∧ phaseInput.certifies oneThreeForm = false := by
  certDecide

/-- Arity: one actual dropped, one added, or the callee's recorded arity
changed, each rejected. -/
example : (withAction oneThreeInput (.call (unit 10) [(arg 0, .numeral 1)])).certifies oneThreeForm = false ∧
    (withAction oneThreeInput (.call (unit 10) [(arg 0, .numeral 1), (arg 1, .numeral 3), (arg 2, .numeral 2)])
      ).certifies oneThreeForm = false ∧
    (withCallees oneThreeInput fun (id, home, _, body) => (id, home, 1, body)).certifies oneThreeForm = false ∧
    (withCallees oneThreeInput fun (id, home, _, body) => (id, home, 3, body)).certifies oneThreeForm = false := by
  certDecide

/-- Home: the callee read as `service` (unit 2, nullary, not recorded), or
recorded at another unit or in another module, each rejected. -/
example : (withAction oneThreeInput (.call (unit 2) [(arg 0, .numeral 1), (arg 1, .numeral 3)])).certifies
      oneThreeForm = false ∧
    (withCallees oneThreeInput fun (id, _, arity, body) => (id, ⟨root, [.unit 2]⟩, arity, body)).certifies
      oneThreeForm = false ∧
    (withCallees oneThreeInput fun (_, home, arity, body) => (.declared ⟨"Other", [.unit 10]⟩, home, arity, body)
      ).certifies oneThreeForm = false := by
  certDecide

/-- Parameters: a parameter's use in the body retargeted to the other
parameter, to `phase`, or to a third parameter, each rejected. -/
example : (retargetRef [.unit 10, .body, .operand 0, .operand 1] (parameterId moveHome 1) oneThreeInput).certifies
      oneThreeForm = false ∧
    (retargetRef [.unit 10, .body, .operand 1, .operand 1] (parameterId moveHome 0) oneThreeInput).certifies
      oneThreeForm = false ∧
    (retargetRef [.unit 10, .body, .operand 1, .operand 1] phaseId oneThreeInput).certifies oneThreeForm = false ∧
    (retargetRef [.unit 10, .body, .operand 1, .operand 1] (parameterId moveHome 2) oneThreeInput).certifies
      oneThreeForm = false := by
  certDecide

/-- Actuals: the reader rejects a primed actual and an operator argument, and
the check rejects a primed actual recorded at the call. -/
example : FairApplyInput.actionAt oneThreeInput.spec callSite
      (call "move" [.postfix .prime (ref "phase"), lit 3]) = none ∧
    FairApplyInput.actionAt oneThreeInput.spec callSite
      (.ref (.operator (.ident "move")) [.lambda ["x"] (ref "x"), .expr (lit 3)] []) = none ∧
    (withAction phaseInput (.call (unit 10) [(arg 0, .postfix .name), (arg 1, .numeral 3)])).certifies
      phaseForm = false := by
  certDecide

/-- Kind, subscript and layout: a flipped kind or an emptied subscript is
rejected, and the bulleted and infix certificates do not cross. -/
example : { oneThreeInput with clauses := oneThreeInput.clauses.map fun (clause : FairApplyClause) => { clause with kind := .strong }
      }.certifies oneThreeForm = false ∧
    { oneThreeInput with clauses := oneThreeInput.clauses.map fun (clause : FairApplyClause) => { clause with subscript := [] }
      }.certifies oneThreeForm = false ∧
    mixedInput.certifies mixedForm = false ∧ oneThreeInput.certifiesBullets oneThreeForm = false := by
  certDecide

end ServiceCycleApply

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ServiceCycleApply.oneThree_certified, ``ServiceCycleApply.threeOne_certified,
      ``ServiceCycleApply.shadow_certified, ``ServiceCycleApply.phase_certified,
      ``ServiceCycleApply.mixed_certified, ``ServiceCycleApply.call_parts, ``ServiceCycleApply.callee_tree,
      ``ServiceCycleApply.call_meanings, ``ServiceCycleApply.shadow_vector, ``ServiceCycleApply.phase_call_state,
      ``ServiceCycleApply.oneThree_formula, ``ServiceCycleApply.threeOne_formula,
      ``ServiceCycleApply.phase_formula, ``ServiceCycleApply.shadow_eq_oneThree,
      ``ServiceCycleApply.mixed_formula, ``ServiceCycleApply.swap_changes_fairness,
      ``PassReference.parameterId_inj, ``PassReference.bindParameters_length,
      ``PassReference.bindParameters_lookup, ``PassReference.bindParameters_lookup_other,
      ``PassReference.Input.denoteArguments_eq_some, ``PassReference.Input.denote_state,
      ``PassReference.FairApplyInput.lowerCall_denote, ``PassReference.FairApplyInput.checkAction_denote,
      ``PassReference.FairApplyInput.denoteCall_eq_some, ``PassReference.FairApplyInput.denoteCallWith_eq_some,
      ``PassReference.FairApplyInput.denoteCall_congr, ``PassReference.FairApplyInput.denoteCall_state,
      ``PassReference.FairApplyInput.denoteCall_fairEnabled, ``PassReference.FairApplyInput.certifies_toFormula,
      ``PassReference.CertifiedFairApply.toFormula_eq, ``PassReference.CertifiedFairApply.sat_iff,
      ``PassReference.CertifiedFairApply.sat_stutterInvariant, ``PassReference.lowerFairApplyCertified_fst,
      ``PassReference.FairApplyInput.certifiesBullets_toFormula,
      ``PassReference.CertifiedFairApplyBullets.toFormula_eq, ``PassReference.CertifiedFairApplyBullets.sat_iff,
      ``PassReference.CertifiedFairApplyBullets.sat_stutterInvariant,
      ``PassReference.lowerFairApplyBulletsCertified_fst,
      ``PassReference.FairApplyInput.ofRegistry_of_unary, ``PassReference.FairApplyInput.ofRegistryBullets_of_unary,
      ``PassReference.FairCallsInput.AgreesApply.certifies,
      ``PassReference.FairCallsInput.AgreesApply.certifiesBullets,
      ``PassReference.FairCallsInput.AgreesApply.denoteCall, ``PassReference.FairCallsInput.AgreesApply.denoteParts,
      ``PassReference.CertifiedFairCalls.toApply, ``PassReference.CertifiedFairCallBullets.toApply,
      ``PassReference.CertifiedFairCalls.toApply_formula, ``PassReference.CertifiedFairCallBullets.toApply_formula,
      ``PassReference.CertifiedFairCalls.denoteFairApply_eq,
      ``PassReference.CertifiedFairCallBullets.denoteFairApplyBullets_eq] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
