module

import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote
meta import Lean

/-! # Safety with direct calls in `Init` and `Next`: `start /\ [][moves]_phase`

**Provenance.** This is an **authored regression, not Quint output**. The pinned
`ServiceCycle.tla` bytes (checked by `SHA256SUMS`) are left as they are; the
test appends, after the pinned `strong`, five definitions typed the way the
exporter types definitions:

```
move(p, q) == phase = p /\ phase' := q        \* unit 10
at(p)      == phase = p                       \* unit 11
start      == at(0)                           \* unit 12
moves      == move(0, 1) \/ move(3, 0)        \* unit 13
spec       == start /\ [][moves]_phase        \* unit 14
```

The appended source was checked only by the repository's parser and resolver,
not by SANY or Apalache. No parser, resolver or exporter proof is claimed.

* **Compiled.** The parser, `resolveWith .levelSyntax`, the unchanged
  `lowerFormula` and the `SpecApply` check run on the bytes. `by_elab` quotes
  the certificate's input and form.
* **Kernel.** The kernel decides `certifies`, reads the direct calls and their
  actuals from the quoted bodies, and derives each formula from the general
  theorems. Swapping the actuals of both `Next` branches,
  `move(0, 1) \/ move(3, 0)` against `move(1, 0) \/ move(0, 3)`, changes which
  behavior is safe: `0, 1, 1, …` satisfies only the first, `0, 3, 3, …` only
  the second. The actual `LET q == 0 IN q` binds the name of the callee's
  second parameter in the caller; the instantiation is capture-free and
  simultaneous, so the branch means `move(0, 1)`.
-/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA

namespace ServiceCycleSpecApply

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

/-- One appended definition with its exporter type. -/
private def typed (type line : String) : String := "\n(*\n  @type: " ++ type ++ ";\n*)\n" ++ line ++ "\n"

/-- The exact export bytes with units 10–14 appended after the pinned `strong`:
the callee `move` (`callee`), `at(p) == phase = p`, `start == init`,
`moves == next` and `spec == body`. -/
private def withCalls (next : String) (callee : String := moveLine) (init : String := "at(0)")
    (body : String := "start /\\ [][moves]_phase") : String :=
  text.replace strongLine (strongLine ++ typed "((Int, Int) => Bool)" callee ++
    typed "((Int) => Bool)" "at(p) == phase = p" ++ typed "(() => Bool)" ("start == " ++ init) ++
    typed "(() => Bool)" ("moves == " ++ next) ++ typed "(() => Bool)" ("spec == " ++ body))

/-- Parse, resolve and run the certified compiled lowering of unit 14. -/
private def certifiedSpecApply (next : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedSpecApply checked signature (.declared ⟨"ServiceCycle", [.unit 14]⟩)) := do
  let .ok module := Surface.Parser.parseModule (withCalls next) | throwError "parse failed"
  match Quint.lowerSpecApplyCertified signature "ServiceCycle" module 14 with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitInput (next : String) : TermElabM Lean.Expr := do
  quoteSpecApplyInput (← certifiedSpecApply next).2.input

private def emitForm (next : String) : TermElabM Lean.Expr := do
  quoteForm (← certifiedSpecApply next).2.formula.form

/-- The certificate APIs a status check runs. -/
private inductive Api where
  | apply | spec

/-- Lower `unit` through `api` with the appended units: `some true` with a
certificate, `some false` without, `none` if parsing, resolution or lowering
fails. -/
private def status (next : String) (api : Api := .apply) (callee : String := moveLine)
    (init : String := "at(0)") (body : String := "start /\\ [][moves]_phase") (unit : Nat := 14) :
    Option Bool := do
  let .ok module := Surface.Parser.parseModule (withCalls next callee init body) | none
  match api with
  | .apply =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecApplyCertified signature "ServiceCycle" module unit | none
    return certificate.isSome
  | .spec =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSafetyCertified signature "ServiceCycle" module unit | none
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
#guard withCalls "move(0, 1) \\/ move(3, 0)" != text
#guard match Surface.Parser.parseModule (withCalls "move(LET q == 0 IN q, 1) \\/ move(3, 0)") with
  | .ok parsed => SurfaceSExp.encodeModuleText { parsed with units := parsed.units.drop 10 } ==
      SurfaceSExp.encodeModuleText { parsed with units := [
        .definition (.operator .ordinary (.ident "move" [.ident "p" 0, .ident "q" 0])
          (bin "/\\" (bin "=" (ref "phase") (ref "p")) (bin ":=" (.postfix .prime (ref "phase")) (ref "q")))),
        .definition (.operator .ordinary (.ident "at" [.ident "p" 0]) (bin "=" (ref "phase") (ref "p"))),
        .definition (.operator .ordinary (.ident "start" []) (call "at" [lit 0])),
        .definition (.operator .ordinary (.ident "moves" [])
          (bin "\\/" (call "move" [.letIn [.definition (.operator .ordinary (.ident "q" []) (lit 0))] (ref "q"),
            lit 1]) (call "move" [lit 3, lit 0]))),
        .definition (.operator .ordinary (.ident "spec" [])
          (bin "/\\" (ref "start") (.prefix .always (.action .square (ref "moves") (ref "phase")))))] }
  | .error _ => false

-- Both orders of the actuals, a caller `LET` named like the callee's parameter, a state actual,
-- a Boolean actual, `\lnot` and `/\` over calls, a call next to a fragment leaf, and a name
-- that expands to a body with calls are certified.
#guard status "move(0, 1) \\/ move(3, 0)" == some true
#guard status "move(1, 0) \\/ move(0, 3)" == some true
#guard status "move(LET q == 0 IN q, 1) \\/ move(3, 0)" == some true
#guard status "move(phase, 1) \\/ move(3, 0)" == some true
#guard status "move(0, 1 = 1) \\/ move(3, 0)" == some true
#guard status "move(0, 1) /\\ ~move(3, 0)" == some true
#guard status "move(0, 1) \\/ (phase = 3 /\\ phase' := 0)" == some true
#guard status "move(0, 1)" (init := "at(0) \\/ at(3)") == some true
#guard status "move(0, 1) \\/ move(3, 0)" (body := "start /\\ [][step]_phase") == some true
#guard status "move(0, 1) \\/ step" == some true
-- The earlier safety certificate is unchanged: it rejects a body with a call
-- and still certifies the pinned `safe`, which this certificate also accepts.
#guard status "move(0, 1) \\/ move(3, 0)" .spec == some false
#guard status "move(0, 1) \\/ move(3, 0)" .spec (unit := 6) == some true
#guard status "move(0, 1) \\/ move(3, 0)" (unit := 6) == some true
-- Exact arity: a call with one or three arguments does not resolve.
#guard status "move(0) \\/ move(3, 0)" == none
#guard status "move(0, 1, 2) \\/ move(3, 0)" == none
-- A primed actual is not state-level.
#guard status "move(phase', 1) \\/ move(3, 0)" == some false
#guard status "move(0, 1) \\/ move(3, phase')" == some false
-- The callee's body may call no other definition, so the call structure is not recursive.
#guard status "move(0, 1)" (callee := "move(p, q) == init /\\ phase' := q") == some false
-- An operator parameter: the higher-order call lowers and gets no certificate.
#guard status "move(LAMBDA x: phase = x, 1)" (callee := "move(F(_), q) == F(q) /\\ phase' := q") == some false
-- Shadowing inside the callee is a resolver error.
#guard status "move(0, 1)" (callee := "move(p, phase) == phase = p") == none
#guard status "move(0, 1)" (callee := "move(p, q) == LET p == q IN phase = p /\\ phase' := q") == none
-- A call is a Boolean branch, not a data operand.
#guard status "phase' = move(0, 1)" == some false

/-! ## Quoted compiled outputs -/

private noncomputable def xInput : SpecApplyInput := by_elab emitInput "move(0, 1) \\/ move(3, 0)"
private noncomputable def xForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "move(0, 1) \\/ move(3, 0)"
private noncomputable def yInput : SpecApplyInput := by_elab emitInput "move(1, 0) \\/ move(0, 3)"
private noncomputable def yForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "move(1, 0) \\/ move(0, 3)"
private noncomputable def shadowInput : SpecApplyInput :=
  by_elab emitInput "move(LET q == 0 IN q, 1) \\/ move(3, 0)"
private noncomputable def shadowForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitForm "move(LET q == 0 IN q, 1) \\/ move(3, 0)"

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def phaseId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
/-- The homes of `move` and `at`. -/
private def moveHome : Site := ⟨root, [.unit 10]⟩
private def atHome : Site := ⟨root, [.unit 11]⟩
/-- The body of `moves`, its two branches and their actuals. -/
private def movesBody : Site := ⟨root, [.unit 13, .body]⟩
private def branch (index : Nat) : Site := movesBody.child (.operand index)
private def arg (index argument : Nat) : Site := (branch index).child (.argument argument)
/-- The call in `start`'s body and its actual. -/
private def startBody : Site := ⟨root, [.unit 12, .body]⟩

-- As in ServiceCycle, let the enclosing declaration's kernel check reduce
-- each closed certificate. Avoid reducing it first in the elaborator or
-- checking it synchronously in a separate auxiliary lemma.
local macro "certDecide" : tactic => `(tactic| run_tac
  Lean.Elab.Tactic.closeMainGoalUsing `certDecide fun goal _ => do
    Lean.Meta.mkDecideProof (← Lean.instantiateMVars goal))

theorem x_certified : xInput.certifies xForm = true := by certDecide
theorem y_certified : yInput.certifies yForm = true := by certDecide
theorem shadow_certified : shadowInput.certifies shadowForm = true := by certDecide

/-- The kernel reads the calls from the quoted bodies: `Init` is `start`
(unit 12), `Next` is `moves` (unit 13), the recorded callees are `move`
(unit 10) with two parameters and `at` (unit 11) with one, `start` is the call
`at(0)` and `moves` is the disjunction of two calls of `move`, each actual at
its own `.argument j`. -/
theorem call_parts :
    xInput.safety.init = unit 12 ∧ xInput.safety.next = unit 13 ∧
    xInput.callees.map (fun entry => (entry.1, entry.2.1, entry.2.2.1)) =
      [(unit 10, moveHome, 2), (unit 11, atHome, 1)] ∧
    ((xInput.safety.definition (unit 12)).bind fun body => CallBody.read body startBody body.body) =
      some (.call (unit 11) [(startBody.child (.argument 0), .numeral 0)]) ∧
    ((xInput.safety.definition (unit 13)).bind fun body => CallBody.read body movesBody body.body) =
      some (.logic (.call (unit 10) [(arg 0 0, .numeral 0), (arg 0 1, .numeral 1)])
        (.call (unit 10) [(arg 1 0, .numeral 3), (arg 1 1, .numeral 0)])) ∧
    ((yInput.safety.definition (unit 13)).bind fun body => CallBody.read body movesBody body.body) =
      some (.logic (.call (unit 10) [(arg 0 0, .numeral 1), (arg 0 1, .numeral 0)])
        (.call (unit 10) [(arg 1 0, .numeral 0), (arg 1 1, .numeral 3)])) ∧
    ((shadowInput.safety.definition (unit 13)).bind fun body => CallBody.read body movesBody body.body) =
      some (.logic (.call (unit 10) [(arg 0 0, .letIn (.numeral 0) .name), (arg 0 1, .numeral 1)])
        (.call (unit 10) [(arg 1 0, .numeral 3), (arg 1 1, .numeral 0)])) := by
  certDecide

/-- Parameters and shadowing, read from the resolver's table: in `move`'s body
`q` is its parameter 1; in the caller's actual `LET q == 0 IN q`, `q` is the
caller's `LET` binder, not `move`'s `q`. -/
theorem callee_tree :
    xInput.safety.spec.target [.unit 10, .body, .operand 1, .operand 1] = some (parameterId moveHome 1) ∧
    shadowInput.safety.spec.target ((arg 0 0).child .body).path =
      some (.declared ((arg 0 0).child (.letDecl 0))) ∧
    (.declared ((arg 0 0).child (.letDecl 0)) : BindingId) ≠ parameterId moveHome 1 := by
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

/-- `start == at(0)`: `at`'s body with its parameter bound to `0`. -/
private noncomputable def startMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current _ => B.ofProp (current phaseId = ops.numeral 0)

/-- `move(a, b) \/ move(c, d)`. -/
private noncomputable def movesMeaning (B : Booleans V) (a b c d : Meaning V) : Meaning V :=
  fun current next => Logic.or.eval B (moveWith B a b current next) (moveWith B c d current next)

/-- Each branch means `move`'s body with both parameters bound at once: the
general `CallScope.denoteCall` in the scope of `moves`'s body, computed by
`rfl`. The shadowing actual means `0`. -/
theorem parts_meanings :
    xInput.denoteParts I.data I.booleans rigid = some (startMeaning I.data I.booleans,
      movesMeaning I.booleans (numeral I.data 0) (numeral I.data 1) (numeral I.data 3) (numeral I.data 0),
      [read]) ∧
    yInput.denoteParts I.data I.booleans rigid = some (startMeaning I.data I.booleans,
      movesMeaning I.booleans (numeral I.data 1) (numeral I.data 0) (numeral I.data 0) (numeral I.data 3),
      [read]) ∧
    shadowInput.denoteParts I.data I.booleans rigid = some (startMeaning I.data I.booleans,
      movesMeaning I.booleans (numeral I.data 0) (numeral I.data 1) (numeral I.data 3) (numeral I.data 0),
      [read]) :=
  ⟨rfl, rfl, rfl⟩

private theorem formula_of_certified {input : SpecApplyInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation)) :
    form.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨_, _, _, parts', equal⟩ := SpecApplyInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

/-- `start /\ [][move(a, b) \/ move(c, d)]_phase`. -/
private noncomputable def movesSpec (a b c d : Meaning V) : Formula (BindingId → V) :=
  safety I.booleans (startMeaning I.data I.booleans) (movesMeaning I.booleans a b c d) [read]

theorem x_formula : xForm.toFormula I rigid =
    movesSpec I (numeral I.data 0) (numeral I.data 1) (numeral I.data 3) (numeral I.data 0) :=
  formula_of_certified I rigid x_certified (parts_meanings I rigid).1
theorem y_formula : yForm.toFormula I rigid =
    movesSpec I (numeral I.data 1) (numeral I.data 0) (numeral I.data 0) (numeral I.data 3) :=
  formula_of_certified I rigid y_certified (parts_meanings I rigid).2.1

/-- **Capture-free instantiation.** The actual `LET q == 0 IN q` names the
callee's second parameter, yet the certified formula is exactly that of
`move(0, 1) \/ move(3, 0)`, although the compiled forms are checked separately. -/
theorem shadow_eq_x : shadowForm.toFormula I rigid = xForm.toFormula I rigid := by
  rw [x_formula, formula_of_certified I rigid shadow_certified (parts_meanings I rigid).2.2]
  rfl

/-! ### Swapping the actuals changes which behavior is safe -/

/-- The behavior whose `phase` takes the numeral `f j` at step `j`. -/
noncomputable def run (f : Nat → Nat) : Behavior (BindingId → V) := fun j _ => I.data.numeral (f j)

/-- `0`, then `1` forever. -/
def toOne (j : Nat) : Nat := if j = 0 then 0 else 1

/-- `0`, then `3` forever. -/
def toThree (j : Nat) : Nat := if j = 0 then 0 else 3

private theorem movesSpec_sat_iff (a b c d : Nat) (f : Nat → Nat) :
    (movesSpec I (numeral I.data a) (numeral I.data b) (numeral I.data c) (numeral I.data d)).Sat (run I f) ↔
      I.data.numeral (f 0) = I.data.numeral 0 ∧ ∀ j,
        ((I.data.numeral (f j) = I.data.numeral a ∧ I.data.numeral (f (j + 1)) = I.data.numeral b) ∨
          (I.data.numeral (f j) = I.data.numeral c ∧ I.data.numeral (f (j + 1)) = I.data.numeral d)) ∨
        [I.data.numeral (f (j + 1))] = [I.data.numeral (f j)] := by
  rw [movesSpec, safety_sat_iff]
  simp only [startMeaning, movesMeaning, moveWith, numeral, read, run, eval_ofProp, Booleans.holds_ofProp,
    Logic.holds, List.map_cons, List.map_nil]

/-- **Swapping the actuals changes which behavior is safe.** `0, 1, 1, …`
satisfies `start /\ [][move(0, 1) \/ move(3, 0)]_phase` and not
`start /\ [][move(1, 0) \/ move(0, 3)]_phase`; `0, 3, 3, …` does the opposite. -/
theorem swap_changes_safety (distinct : Function.Injective I.data.numeral) :
    ((xForm.toFormula I rigid).Sat (run I toOne) ∧ ¬ (yForm.toFormula I rigid).Sat (run I toOne)) ∧
    (¬ (xForm.toFormula I rigid).Sat (run I toThree) ∧ (yForm.toFormula I rigid).Sat (run I toThree)) := by
  have ne : ∀ {m n : Nat}, m ≠ n → I.data.numeral m ≠ I.data.numeral n := fun h e => h (distinct e)
  rw [x_formula, y_formula, movesSpec_sat_iff, movesSpec_sat_iff, movesSpec_sat_iff, movesSpec_sat_iff]
  refine ⟨⟨⟨rfl, fun j => ?_⟩, fun ⟨_, steps⟩ => ?_⟩, ⟨fun ⟨_, steps⟩ => ?_, ⟨rfl, fun j => ?_⟩⟩⟩
  · rcases j with _ | j
    · exact .inl (.inl ⟨rfl, rfl⟩)
    · exact .inr (by simp [toOne])
  · rcases steps 0 with ((⟨h, -⟩ | ⟨-, h⟩) | h)
    · exact ne (by decide) h
    · exact ne (by decide) h
    · exact ne (by decide) (List.cons.inj h).1
  · rcases steps 0 with ((⟨-, h⟩ | ⟨h, -⟩) | h)
    · exact ne (by decide) h
    · exact ne (by decide) h
    · exact ne (by decide) (List.cons.inj h).1
  · rcases j with _ | j
    · exact .inl (.inr ⟨rfl, rfl⟩)
    · exact .inr (by simp [toThree])

/-- The pinned `safe` keeps its `Spec` certificate, and as a certificate here
it has the same reference formula (`CertifiedSpec.denoteSpecApply_eq`). -/
theorem spec_api (registry : CheckedRegistry) (id : BindingId) (certified : CertifiedSpec registry noPrimitives id) :
    certified.toApply.formula = certified.formula ∧
      denoteSpecApply I.data I.booleans rigid registry id = denoteSpec I.data I.booleans rigid registry id :=
  ⟨certified.toApply_formula, certified.denoteSpecApply_eq I rigid⟩

end Meaning

/-! ## Kernel controls: each call is bound to its callee, its home, its arity and each actual's position -/

/-- The input with one reference retargeted. -/
private def retargetRef (path : Path) (id : BindingId) (input : SpecApplyInput) : SpecApplyInput :=
  { input with safety := { input.safety with spec := { input.safety.spec with
      references := input.safety.spec.references.map fun (p, reference) =>
        if p = path then (p, { reference with target := id }) else (p, reference) } } }

/-- The input with each recorded callee edited. -/
private def withCallees (input : SpecApplyInput)
    (edit : BindingId × Site × Nat × Surface.Expr → BindingId × Site × Nat × Surface.Expr) : SpecApplyInput :=
  { input with callees := input.callees.map edit }

/-- The input with `moves`'s parsed body replaced. -/
private def withMoves (input : SpecApplyInput) (body : Expr) : SpecApplyInput :=
  let edit : BindingId × Site × Expr → BindingId × Site × Expr := fun entry =>
    if entry.1 = unit 13 then (entry.1, entry.2.1, body) else entry
  { input with safety := { input.safety with definitions := input.safety.definitions.map edit } }

/-- Swapping the actuals: the two certificates do not cross, and recording
the branches of `move(0, 1) \/ move(3, 0)` with swapped actuals or in the
other order is rejected. -/
example : xInput.certifies yForm = false ∧ yInput.certifies xForm = false ∧
    (withMoves xInput (bin "\\/" (call "move" [lit 1, lit 0]) (call "move" [lit 0, lit 3]))).certifies
      xForm = false ∧
    (withMoves xInput (bin "\\/" (call "move" [lit 3, lit 0]) (call "move" [lit 0, lit 1]))).certifies
      xForm = false := by
  certDecide

/-- Arity: one actual dropped or one added in the parsed body, or the
callee's recorded arity changed, each rejected. -/
example : (withMoves xInput (bin "\\/" (call "move" [lit 0]) (call "move" [lit 3, lit 0]))).certifies
      xForm = false ∧
    (withMoves xInput (bin "\\/" (call "move" [lit 0, lit 1, lit 2]) (call "move" [lit 3, lit 0]))).certifies
      xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (id, home, if id = unit 10 then 1 else arity, body)).certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (id, home, if id = unit 10 then 3 else arity, body)).certifies xForm = false := by
  certDecide

/-- Home: the first branch's call retargeted to `service` (unit 2, nullary,
not recorded) or to `at` (unit 11, one parameter), or `move` recorded at
another unit or in another module, each rejected. -/
example : (retargetRef (branch 0).path (unit 2) xInput).certifies xForm = false ∧
    (retargetRef (branch 0).path (unit 11) xInput).certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (id, if id = unit 10 then ⟨root, [.unit 2]⟩ else home, arity, body)).certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (if id = unit 10 then .declared ⟨"Other", [.unit 10]⟩ else id, home, arity, body)).certifies
      xForm = false := by
  certDecide

/-- Parameters: a parameter's use in `move`'s body retargeted to the other
parameter, to `phase`, or to a third parameter, each rejected. -/
example : (retargetRef [.unit 10, .body, .operand 0, .operand 1] (parameterId moveHome 1) xInput).certifies
      xForm = false ∧
    (retargetRef [.unit 10, .body, .operand 1, .operand 1] (parameterId moveHome 0) xInput).certifies
      xForm = false ∧
    (retargetRef [.unit 10, .body, .operand 1, .operand 1] phaseId xInput).certifies xForm = false ∧
    (retargetRef [.unit 10, .body, .operand 1, .operand 1] (parameterId moveHome 2) xInput).certifies
      xForm = false := by
  certDecide

/-- Actuals: the reader rejects a primed actual and an operator argument, and
the check rejects a body whose actual is primed. Retargeting the disjunction
to `\land` is rejected. -/
example : CallBody.read xInput.safety.spec (branch 0) (call "move" [.postfix .prime (ref "phase"), lit 1]) =
      none ∧
    CallBody.read xInput.safety.spec (branch 0)
      (.ref (.operator (.ident "move")) [.lambda ["x"] (ref "x"), .expr (lit 1)] []) = none ∧
    (withMoves xInput (bin "\\/" (call "move" [.postfix .prime (ref "phase"), lit 1])
      (call "move" [lit 3, lit 0]))).certifies xForm = false ∧
    (retargetRef movesBody.path (.builtin (.symbol .infix "\\land")) xInput).certifies xForm = false := by
  certDecide

end ServiceCycleSpecApply

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ServiceCycleSpecApply.x_certified, ``ServiceCycleSpecApply.y_certified,
      ``ServiceCycleSpecApply.shadow_certified, ``ServiceCycleSpecApply.call_parts,
      ``ServiceCycleSpecApply.callee_tree, ``ServiceCycleSpecApply.parts_meanings,
      ``ServiceCycleSpecApply.x_formula, ``ServiceCycleSpecApply.y_formula,
      ``ServiceCycleSpecApply.shadow_eq_x, ``ServiceCycleSpecApply.swap_changes_safety,
      ``ServiceCycleSpecApply.spec_api,
      ``PassReference.CallScope.checkCall_denote, ``PassReference.CallScope.denoteCall_eq_some,
      ``PassReference.CallScope.denoteCallWith_eq_some, ``PassReference.CallScope.denoteCall_state,
      ``PassReference.SpecApplyInput.checkBody_denote, ``PassReference.SpecApplyInput.checkDefinition_denote,
      ``PassReference.SpecApplyInput.denoteBody_call, ``PassReference.SpecApplyInput.certifies_toFormula,
      ``PassReference.CertifiedSpecApply.toFormula_eq, ``PassReference.CertifiedSpecApply.sat_iff,
      ``PassReference.CertifiedSpecApply.sat_stutterInvariant, ``PassReference.lowerSpecApplyCertified_fst,
      ``PassReference.SpecApplyInput.certifies_of_spec, ``PassReference.SpecApplyInput.denoteParts_of_spec,
      ``PassReference.CertifiedSpec.toApply, ``PassReference.CertifiedSpec.toApply_formula,
      ``PassReference.CertifiedSpec.denoteSpecApply_eq] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
