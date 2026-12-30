module

import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote
meta import Lean

/-! # Calls as the operands of a safety specification: `Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>`

**Provenance.** [CallSpec.tla](CallSpec.tla) is an **authored standalone
fixture, not Quint output**. No pinned export is edited: `SHA256SUMS` and the
Quint bytes are unchanged. It was checked only by the repository's parser and
resolver, not by SANY or Apalache. Its units are

```
x, y                                                   \* units 0, 1
Start(a, b) == x = a /\ y = b                          \* unit 2, state-level
Step(u, v)  == x = u /\ x' := v /\ y' := y             \* unit 3
Begin(a)    == x' := a /\ y' := 0                      \* unit 4, action-level
spec        == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>  \* unit 5
swapped     == Start(1, 0) /\ [][Step(1, 0)]_<<x, y>>  \* unit 6
back        == Start(0, 0) /\ [][Step(1, 0)]_<<x, y>>  \* unit 7
narrow      == Start(0, 0) /\ [][Step(0, 1)]_x         \* unit 8
init0       == Start(0, 0)                             \* unit 9
next0       == Step(0, 1)                              \* unit 10
named       == init0 /\ [][next0]_<<x, y>>             \* unit 11
```

* **Compiled.** The parser reads the bytes as the authored trees (`#guard`).
  The resolver (`resolveWith .levelSyntax`), the unchanged `lowerFormula` and
  the `SpecCallInput` check run on them; `by_elab` quotes each certificate's
  input and form.
* **Kernel.** `source_trees`: the quoted inputs hold exactly the authored
  trees the parser produced (by `rfl`). The kernel then re-reads the operands
  from the quoted body (`SpecCallInput.parts`), decides `certifies`, and
  derives each formula from the general theorems. The actuals decide which
  behaviors are safe (`actuals_change_safety`), and so does the subscript
  (`subscript_changes_safety`).
* **Not proved.** The parser, the resolver, the level check and the compiled
  lowering are validated on these outputs only.
-/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA

namespace CallSpec

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open Surface (Expr ModuleUnit)

meta section

open Lean Elab Term

private def text : String := include_str "CallSpec.tla"

/-- The line of `spec` (unit 5), which the controls replace. -/
private def specLine : String := "spec == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>>"

/-- The fixture with `spec`'s line replaced. -/
private def variant (line : String) : String := text.replace specLine line

/-- Parse, resolve and run the certified compiled lowering of `unit`. -/
private def certified (unit : Nat) : TermElabM ((checked : CheckedRegistry) ×
    CertifiedSpecCall checked signature (.declared ⟨"CallSpec", [.unit unit]⟩)) := do
  let .ok module := Surface.Parser.parseModule text | throwError "parse failed"
  match Quint.lowerSpecCallCertified signature "CallSpec" module unit with
  | .error _ => throwError "resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitInput (unit : Nat) : TermElabM Lean.Expr := do
  quoteSpecCallInput (← certified unit).2.input

private def emitForm (unit : Nat) : TermElabM Lean.Expr := do
  quoteForm (← certified unit).2.formula.form

/-- `named` (unit 11) through the earlier `SpecApply` entry point. -/
private def emitApplyInput : TermElabM Lean.Expr := do
  let .ok module := Surface.Parser.parseModule text | throwError "parse failed"
  let .ok ⟨_, _, some certificate⟩ := Quint.lowerSpecApplyCertified signature "CallSpec" module 11
    | throwError "no certificate"
  quoteSpecApplyInput certificate.input

/-- The certificate APIs a status check runs. -/
private inductive Api where
  | call | apply | spec

/-- Lower `unit` of `source` through `api`: `some true` with a certificate,
`some false` without, `none` if parsing, resolution or lowering fails. -/
private def status (source : String) (unit : Nat := 5) (api : Api := .call) : Option Bool := do
  let .ok module := Surface.Parser.parseModule source | none
  match api with
  | .call =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecCallCertified signature "CallSpec" module unit | none
    return certificate.isSome
  | .apply =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecApplyCertified signature "CallSpec" module unit | none
    return certificate.isSome
  | .spec =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSafetyCertified signature "CallSpec" module unit | none
    return certificate.isSome

end

/-! ## The parsed fixture -/

private def ref (name : String) : Expr := .ref (.operator (.ident name)) [] []
private def bin (op : String) (left right : Expr) : Expr := .infix (.symbol op) left right
private def lit (n : Nat) : Expr := .literal (.natural n)
private def primed (name : String) : Expr := .postfix .prime (ref name)
/-- The parsed call `name(actuals)`. -/
private def call (name : String) (actuals : List Expr) : Expr :=
  .ref (.operator (.ident name)) (actuals.map .expr) []
/-- The parsed `Init /\ [][Next]_sub`. -/
private def safetyTree (init next sub : Expr) : Expr :=
  bin "/\\" init (.prefix .always (.action .square next sub))
private def pair : Expr := .tuple [ref "x", ref "y"]

/-- The bodies of `Start`, `Step` and `Begin`. -/
private def startTree : Expr := bin "/\\" (bin "=" (ref "x") (ref "a")) (bin "=" (ref "y") (ref "b"))
private def stepTree : Expr :=
  bin "/\\" (bin "/\\" (bin "=" (ref "x") (ref "u")) (bin ":=" (primed "x") (ref "v")))
    (bin ":=" (primed "y") (ref "y"))
private def beginTree : Expr := bin "/\\" (bin ":=" (primed "x") (ref "a")) (bin ":=" (primed "y") (lit 0))
private def specTree : Expr := safetyTree (call "Start" [lit 0, lit 0]) (call "Step" [lit 0, lit 1]) pair
private def swappedTree : Expr := safetyTree (call "Start" [lit 1, lit 0]) (call "Step" [lit 1, lit 0]) pair
private def backTree : Expr := safetyTree (call "Start" [lit 0, lit 0]) (call "Step" [lit 1, lit 0]) pair
private def narrowTree : Expr := safetyTree (call "Start" [lit 0, lit 0]) (call "Step" [lit 0, lit 1]) (ref "x")

private def defn (name : String) (parameters : List String) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name (parameters.map (.ident · 0))) body)

-- The parser reads the definitions of the fixture as exactly these trees.
#guard match Surface.Parser.parseModule text with
  | .ok parsed => SurfaceSExp.encodeModuleText { parsed with units := parsed.units.drop 2 } ==
      SurfaceSExp.encodeModuleText { parsed with units := [
        defn "Start" ["a", "b"] startTree, defn "Step" ["u", "v"] stepTree, defn "Begin" ["a"] beginTree,
        defn "spec" [] specTree, defn "swapped" [] swappedTree, defn "back" [] backTree,
        defn "narrow" [] narrowTree, defn "init0" [] (call "Start" [lit 0, lit 0]),
        defn "next0" [] (call "Step" [lit 0, lit 1]),
        defn "named" [] (safetyTree (ref "init0") (ref "next0") pair)] }
  | .error _ => false
#guard variant "spec == Start(1, 0) /\\ [][Step(0, 1)]_<<x, y>>" != text

/-! ## Compiled controls -/

-- Calls as both operands are certified, with literal, state, Boolean and `LET` actuals,
-- and with either subscript; a named spec is certified here too.
#guard status text 5 == some true
#guard status text 6 == some true
#guard status text 7 == some true
#guard status text 8 == some true
#guard status text 11 == some true
#guard status (variant "spec == Start(x, y) /\\ [][Step(x, 1 = 1)]_<<x, y>>") == some true
#guard status (variant "spec == Start(LET b == 0 IN b, 0) /\\ [][Step(0, 1)]_<<x, y>>") == some true
#guard status (variant "spec == Start(0, 0) /\\ [][Step(0, 1)]_<<y, x>>") == some true
-- An action-level callee as `Next` is certified.
#guard status (variant "spec == Start(0, 0) /\\ [][Begin(1)]_<<x, y>>") == some true
-- The earlier APIs: `SpecApply` gets no certificate for call operands and certifies `named`;
-- `Spec` certifies neither, since `named`'s bodies are calls.
#guard status text 5 .apply == some false
#guard status text 11 .apply == some true
#guard status text 5 .spec == some false
#guard status text 11 .spec == some false
-- Action-level `Init`: the level check rejects `Begin(0)`, `Step(0, 1)` or a primed actual
-- as the left conjunct. (The kernel control below separates the certificate's own gate.)
#guard status (variant "spec == Begin(0) /\\ [][Step(0, 1)]_<<x, y>>") == none
#guard status (variant "spec == Step(0, 1) /\\ [][Step(0, 1)]_<<x, y>>") == none
#guard status (variant "spec == Start(x', 0) /\\ [][Step(0, 1)]_<<x, y>>") == none
-- A primed actual of `Next` lowers and gets no certificate, in either position.
#guard status (variant "spec == Start(0, 0) /\\ [][Step(x', 1)]_<<x, y>>") == some false
#guard status (variant "spec == Start(0, 0) /\\ [][Step(0, y')]_<<x, y>>") == some false
-- Exact arity: one argument short or one too many does not resolve.
#guard status (variant "spec == Start(0) /\\ [][Step(0, 1)]_<<x, y>>") == none
#guard status (variant "spec == Start(0, 0) /\\ [][Step(0, 1, 2)]_<<x, y>>") == none
-- Shape: operands swapped, a disjunction of calls as `Next` (admitted only inside a named
-- body), `\/` for `/\`, and an unbracketed box get no certificate or do not lower.
#guard status (variant "spec == [][Step(0, 1)]_<<x, y>> /\\ Start(0, 0)") == some false
#guard status (variant "spec == Start(0, 0) /\\ [][Step(0, 1) \\/ Step(1, 0)]_<<x, y>>") == some false
#guard status (variant "spec == Start(0, 0) \\/ [][Step(0, 1)]_<<x, y>>") == some false
#guard status (variant "spec == Start(0, 0) /\\ [](Step(0, 1))") == none
-- Higher-order: a callee with an operator parameter lowers and gets no certificate.
#guard status (variant
  "Hi(F(_)) == F(x) /\\ x' := 0\n\nspec == Start(0, 0) /\\ [][Hi(LAMBDA z: z = 0)]_<<x, y>>") 6 == some false

/-! ## Quoted compiled outputs -/

private noncomputable def xInput : SpecCallInput := by_elab emitInput 5
private noncomputable def xForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 5
private noncomputable def yInput : SpecCallInput := by_elab emitInput 6
private noncomputable def yForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 6
private noncomputable def backInput : SpecCallInput := by_elab emitInput 7
private noncomputable def backForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 7
private noncomputable def narrowInput : SpecCallInput := by_elab emitInput 8
private noncomputable def narrowForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 8
private noncomputable def namedInput : SpecCallInput := by_elab emitInput 11
private noncomputable def namedForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 11
private noncomputable def namedApply : SpecApplyInput := by_elab emitApplyInput

private def root : ModuleId := "CallSpec"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def xId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
private def yId : BindingId := .declared ⟨root, [.unit 1, .member 0]⟩
/-- The body of unit `n`, its `Init` operand, its `Next` operand and their actuals. -/
private def body (n : Nat) : Site := ⟨root, [.unit n, .body]⟩
private def initAt (n : Nat) : Site := (body n).child (.operand 0)
private def nextAt (n : Nat) : Site := (((body n).child (.operand 1)).child (.operand 0)).child (.operand 0)
private def actual (operand : Site) (j : Nat) : Site := operand.child (.argument j)
/-- The operand `callee(a, b)` with numeral actuals at their sites. -/
private def callAt (callee : BindingId) (operand : Site) (a b : Nat) : FairApplyAction :=
  .call callee [(actual operand 0, .numeral a), (actual operand 1, .numeral b)]

/-- **Source to quoted input.** The quoted inputs carry exactly the authored
trees that the `#guard` above shows the parser produced from the bytes. -/
theorem source_trees :
    xInput.spec.body = specTree ∧ yInput.spec.body = swappedTree ∧ backInput.spec.body = backTree ∧
    narrowInput.spec.body = narrowTree ∧
    xInput.callees.map (fun entry => entry.2.2.2) = [startTree, stepTree, beginTree] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- As in ServiceCycle, let the enclosing declaration's kernel check reduce
-- each closed certificate. Avoid reducing it first in the elaborator or
-- checking it synchronously in a separate auxiliary lemma.
local macro "certDecide" : tactic => `(tactic| run_tac
  Lean.Elab.Tactic.closeMainGoalUsing `certDecide fun goal _ => do
    Lean.Meta.mkDecideProof (← Lean.instantiateMVars goal))

theorem x_certified : xInput.certifies xForm = true := by certDecide
theorem y_certified : yInput.certifies yForm = true := by certDecide
theorem back_certified : backInput.certifies backForm = true := by certDecide
theorem narrow_certified : narrowInput.certifies narrowForm = true := by certDecide
theorem named_certified : namedInput.certifies namedForm = true := by certDecide

/-- The kernel reads the operands from the quoted body: `Init` is the call
`Start(0, 0)` and `Next` the call `Step(0, 1)`, each actual at its own
`.argument j`, the subscript is `<<x, y>>`, and the recorded callees are
`Start` and `Step` with two parameters and `Begin` with one. `named` has
named operands. -/
theorem operand_parts :
    SpecCallInput.parts xInput.spec = some (xInput.init, xInput.next, xInput.subscript) ∧
    xInput.init = callAt (unit 2) (initAt 5) 0 0 ∧ xInput.next = callAt (unit 3) (nextAt 5) 0 1 ∧
    xInput.subscript.map Prod.snd = [.name, .name] ∧
    yInput.init = callAt (unit 2) (initAt 6) 1 0 ∧ yInput.next = callAt (unit 3) (nextAt 6) 1 0 ∧
    backInput.init = callAt (unit 2) (initAt 7) 0 0 ∧ backInput.next = callAt (unit 3) (nextAt 7) 1 0 ∧
    narrowInput.subscript.map Prod.snd = [.name] ∧
    xInput.callees.map (fun entry => (entry.1, entry.2.2.1)) = [(unit 2, 2), (unit 3, 2), (unit 4, 1)] ∧
    namedInput.init = .named (unit 9) ∧ namedInput.next = .named (unit 10) := by
  certDecide

/-- `Init`'s callee is state-level; `Step` and `Begin` are not. -/
theorem state_callees :
    xInput.scope.stateCallee (unit 2) = true ∧ xInput.scope.stateCallee (unit 3) = false ∧
    xInput.scope.stateCallee (unit 4) = false := by
  certDecide

/-! ## Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def numeral (ops : DataOperations V) (n : Nat) : Meaning V := fun _ _ => ops.numeral n

private def readX : Meaning V := fun current _ => current xId
private def readY : Meaning V := fun current _ => current yId

/-- `Start(a, b)`: `Start`'s body with both parameters bound at once. -/
private noncomputable def startWith (B : Booleans V) (a b : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B (B.ofProp (current xId = a current next))
    (B.ofProp (current yId = b current next))

/-- `Step(u, v)`. -/
private noncomputable def stepWith (B : Booleans V) (u v : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B
    (Logic.and.eval B (B.ofProp (current xId = u current next)) (B.ofProp (next xId = v current next)))
    (B.ofProp (next yId = current yId))

/-- The operands mean `CallScope.denoteCall` in the scope of the selected
definition, computed by `rfl`. -/
theorem parts_meanings :
    xInput.denoteParts I.data I.booleans rigid = some (startWith I.booleans (numeral I.data 0) (numeral I.data 0),
      stepWith I.booleans (numeral I.data 0) (numeral I.data 1), [readX, readY]) ∧
    yInput.denoteParts I.data I.booleans rigid = some (startWith I.booleans (numeral I.data 1) (numeral I.data 0),
      stepWith I.booleans (numeral I.data 1) (numeral I.data 0), [readX, readY]) ∧
    backInput.denoteParts I.data I.booleans rigid = some (startWith I.booleans (numeral I.data 0)
      (numeral I.data 0), stepWith I.booleans (numeral I.data 1) (numeral I.data 0), [readX, readY]) ∧
    narrowInput.denoteParts I.data I.booleans rigid = some (startWith I.booleans (numeral I.data 0)
      (numeral I.data 0), stepWith I.booleans (numeral I.data 0) (numeral I.data 1), [readX]) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem formula_of_certified {input : SpecCallInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation)) :
    form.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨_, _, _, parts', equal⟩ := SpecCallInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

/-- `Start(a, b) /\ [][Step(u, v)]_observation`. -/
private noncomputable def callSpec (a b u v : Nat) (observation : List (Meaning V)) : Formula (BindingId → V) :=
  safety I.booleans (startWith I.booleans (numeral I.data a) (numeral I.data b))
    (stepWith I.booleans (numeral I.data u) (numeral I.data v)) observation

theorem x_formula : xForm.toFormula I rigid = callSpec I 0 0 0 1 [readX, readY] :=
  formula_of_certified I rigid x_certified (parts_meanings I rigid).1
theorem y_formula : yForm.toFormula I rigid = callSpec I 1 0 1 0 [readX, readY] :=
  formula_of_certified I rigid y_certified (parts_meanings I rigid).2.1
theorem back_formula : backForm.toFormula I rigid = callSpec I 0 0 1 0 [readX, readY] :=
  formula_of_certified I rigid back_certified (parts_meanings I rigid).2.2.1
theorem narrow_formula : narrowForm.toFormula I rigid = callSpec I 0 0 0 1 [readX] :=
  formula_of_certified I rigid narrow_certified (parts_meanings I rigid).2.2.2

/-! ### The actuals and the subscript change which behaviors are safe -/

/-- The behavior whose `x` and `y` take the numerals `fx j` and `fy j` at step `j`. -/
noncomputable def run (fx fy : Nat → Nat) : Behavior (BindingId → V) :=
  fun j id => if id = yId then I.data.numeral (fy j) else I.data.numeral (fx j)

/-- `n` at step 0, then `m` forever. -/
def jump (n m j : Nat) : Nat := if j = 0 then n else m

private theorem run_x (fx fy : Nat → Nat) (j : Nat) : run I fx fy j xId = I.data.numeral (fx j) := by
  simp [run, xId, yId]
private theorem run_y (fx fy : Nat → Nat) (j : Nat) : run I fx fy j yId = I.data.numeral (fy j) := by
  simp [run]

private theorem callSpec_sat_iff (a b u v : Nat) (observation : List (Meaning V)) (fx fy : Nat → Nat) :
    (callSpec I a b u v observation).Sat (run I fx fy) ↔
      (I.data.numeral (fx 0) = I.data.numeral a ∧ I.data.numeral (fy 0) = I.data.numeral b) ∧ ∀ j,
        ((I.data.numeral (fx j) = I.data.numeral u ∧ I.data.numeral (fx (j + 1)) = I.data.numeral v) ∧
          I.data.numeral (fy (j + 1)) = I.data.numeral (fy j)) ∨
        observation.map (fun meaning => meaning (run I fx fy (j + 1)) (run I fx fy (j + 1))) =
          observation.map fun meaning => meaning (run I fx fy j) (run I fx fy j) := by
  rw [callSpec, safety_sat_iff]
  simp only [startWith, stepWith, numeral, eval_ofProp, Booleans.holds_ofProp, Logic.holds, run_x, run_y]

/-- **The actuals decide which behaviors are safe.** With `y` constant at `0`:
`x = 0, 1, 1, …` satisfies `spec` and neither `swapped` (both operands'
actuals swapped) nor `back` (only `Next`'s actuals swapped); `x = 1, 0, 0, …`
satisfies `swapped` and not `spec`. -/
theorem actuals_change_safety (distinct : Function.Injective I.data.numeral) :
    (xForm.toFormula I rigid).Sat (run I (jump 0 1) fun _ => 0) ∧
    ¬ (yForm.toFormula I rigid).Sat (run I (jump 0 1) fun _ => 0) ∧
    ¬ (backForm.toFormula I rigid).Sat (run I (jump 0 1) fun _ => 0) ∧
    (yForm.toFormula I rigid).Sat (run I (jump 1 0) fun _ => 0) ∧
    ¬ (xForm.toFormula I rigid).Sat (run I (jump 1 0) fun _ => 0) := by
  have ne : ∀ {m n : Nat}, m ≠ n → I.data.numeral m ≠ I.data.numeral n := fun h e => h (distinct e)
  rw [x_formula, y_formula, back_formula, callSpec_sat_iff, callSpec_sat_iff, callSpec_sat_iff,
    callSpec_sat_iff, callSpec_sat_iff]
  refine ⟨⟨⟨rfl, rfl⟩, fun j => ?_⟩, fun ⟨⟨h, _⟩, _⟩ => ne (by decide) h, fun ⟨_, steps⟩ => ?_,
    ⟨⟨rfl, rfl⟩, fun j => ?_⟩, fun ⟨⟨h, _⟩, _⟩ => ne (by decide) h⟩
  · rcases j with _ | j
    · exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact .inr (by simp [jump, readX, readY, run_x, run_y])
  · rcases steps 0 with (⟨⟨h, -⟩, -⟩ | h)
    · exact ne (by decide) h
    · simp only [List.map_cons, List.map_nil, readX, readY, run_x, run_y, List.cons.injEq] at h
      exact ne (by decide) h.1
  · rcases j with _ | j
    · exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact .inr (by simp [jump, readX, readY, run_x, run_y])

/-- **The subscript decides which behaviors are safe.** A step that changes
only `y` stutters under `_x` and not under `_<<x, y>>`: `x = 0, 0, …` with
`y = 0, 1, 1, …` satisfies `narrow` and not `spec`. -/
theorem subscript_changes_safety (distinct : Function.Injective I.data.numeral) :
    (narrowForm.toFormula I rigid).Sat (run I (fun _ => 0) (jump 0 1)) ∧
    ¬ (xForm.toFormula I rigid).Sat (run I (fun _ => 0) (jump 0 1)) := by
  have ne : ∀ {m n : Nat}, m ≠ n → I.data.numeral m ≠ I.data.numeral n := fun h e => h (distinct e)
  rw [x_formula, narrow_formula, callSpec_sat_iff, callSpec_sat_iff]
  refine ⟨⟨⟨rfl, rfl⟩, fun j => .inr (by simp [readX, run_x])⟩, fun ⟨_, steps⟩ => ?_⟩
  rcases steps 0 with (⟨⟨-, h⟩, -⟩ | h)
  · exact ne (by decide) h
  · simp only [List.map_cons, List.map_nil, readX, readY, run_x, run_y, List.cons.injEq] at h
    exact ne (by decide) h.2.1

include rigid in
/-- A state-level `Init` call means a state function (here `Start(0, 0)`). -/
theorem init_state : ∀ current next next',
    startWith I.booleans (numeral I.data 0) (numeral I.data 0) current next =
      startWith I.booleans (numeral I.data 0) (numeral I.data 0) current next' :=
  SpecCallInput.denoteOperand_call_state rigid xInput (ops := I.data) (B := I.booleans) (callee := unit 2)
    (arguments := [(actual (initAt 5) 0, .numeral 0), (actual (initAt 5) 1, .numeral 0)]) rfl

/-- **The `SpecApply` API.** `named` has the same input through both entry
points, the `SpecApply` check is this check, and every `SpecApply`
certificate is a certificate here with the same reference formula. -/
theorem apply_api (registry : CheckedRegistry) (id : BindingId)
    (certified : CertifiedSpecApply registry noPrimitives id) :
    (SpecCallInput.ofApply namedApply).certifies namedForm = true ∧
      certified.toCall.formula = certified.formula ∧
      denoteSpecCall I.data I.booleans rigid registry id = denoteSpecApply I.data I.booleans rigid registry id :=
  ⟨(SpecCallInput.certifies_ofApply _ _).trans (by certDecide), certified.toCall_formula,
    certified.denoteSpecCall_eq I rigid⟩

end Meaning

/-! ## Kernel controls -/

/-- The input with one reference retargeted. -/
private def retargetRef (path : Path) (id : BindingId) (input : SpecCallInput) : SpecCallInput :=
  { input with spec := { input.spec with references := input.spec.references.map fun (p, reference) =>
      if p = path then (p, { reference with target := id }) else (p, reference) } }

/-- The input with each recorded callee edited. -/
private def withCallees (input : SpecCallInput)
    (edit : BindingId × Site × Nat × Surface.Expr → BindingId × Site × Nat × Surface.Expr) : SpecCallInput :=
  { input with callees := input.callees.map edit }

/-- Actuals: the certificates do not cross, and swapping the recorded actuals
of either operand is rejected. -/
example : xInput.certifies yForm = false ∧ yInput.certifies xForm = false ∧
    xInput.certifies backForm = false ∧ backInput.certifies xForm = false ∧
    { xInput with init := callAt (unit 2) (initAt 5) 1 0 }.certifies xForm = false ∧
    { xInput with next := callAt (unit 3) (nextAt 5) 1 0 }.certifies xForm = false := by
  certDecide

/-- Subscript: `_x` and `_<<x, y>>` do not cross, and a reversed or shortened
recorded subscript is rejected. -/
example : xInput.certifies narrowForm = false ∧ narrowInput.certifies xForm = false ∧
    { xInput with subscript := xInput.subscript.reverse }.certifies xForm = false ∧
    { xInput with subscript := xInput.subscript.take 1 }.certifies xForm = false := by
  certDecide

/-- Arity: a dropped or added actual in either operand, or a recorded arity
of 1 or 3, each rejected. -/
example : { xInput with init := .call (unit 2) [(actual (initAt 5) 0, .numeral 0)] }.certifies xForm = false ∧
    { xInput with next := .call (unit 3) [(actual (nextAt 5) 0, .numeral 0), (actual (nextAt 5) 1, .numeral 1),
      (actual (nextAt 5) 2, .numeral 2)] }.certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (id, home, if id = unit 3 then 1 else arity, body)).certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (id, home, if id = unit 2 then 3 else arity, body)).certifies xForm = false := by
  certDecide

/-- Home: an operand retargeted to the other callee, `Step` recorded at
another unit or in another module, or the operand calls read from a body
whose call is retargeted, each rejected. -/
example : { xInput with next := callAt (unit 2) (nextAt 5) 0 1 }.certifies xForm = false ∧
    { xInput with init := callAt (unit 4) (initAt 5) 0 0 }.certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (id, if id = unit 3 then ⟨root, [.unit 4]⟩ else home, arity, body)).certifies xForm = false ∧
    (withCallees xInput fun (id, home, arity, body) =>
      (if id = unit 3 then .declared ⟨"Other", [.unit 3]⟩ else id, home, arity, body)).certifies
      xForm = false ∧
    SpecCallInput.parts (retargetRef (nextAt 5).path (unit 2) xInput).spec =
      some (xInput.init, callAt (unit 2) (nextAt 5) 0 1, xInput.subscript) := by
  certDecide

/-- Prime in an actual: the reader rejects a primed actual in either
operand, and the check rejects a recorded primed actual. -/
example : FairApplyInput.actionAt xInput.spec (initAt 5) (call "Start" [primed "x", lit 0]) = none ∧
    FairApplyInput.actionAt xInput.spec (nextAt 5) (call "Step" [lit 0, primed "y"]) = none ∧
    { xInput with next := .call (unit 3) [(actual (nextAt 5) 0, .postfix .name),
      (actual (nextAt 5) 1, .numeral 1)] }.certifies xForm = false := by
  certDecide

/-- No higher-order or INSTANCE call: the reader rejects an operator
argument and a qualified call `I!Step(0, 1)`. -/
example : FairApplyInput.actionAt xInput.spec (nextAt 5)
      (.ref (.operator (.ident "Step")) [.lambda ["z"] (ref "z"), .expr (lit 1)] []) = none ∧
    FairApplyInput.actionAt xInput.spec (nextAt 5)
      (.ref (.operator (.ident "I")) [] [.named (.ident "Step") [.expr (lit 0), .expr (lit 1)]]) = none := by
  certDecide

/-- The compiled form with `Next`'s predicate also as `Init`. -/
private def nextAsInit : DataElab.Temporal.Form noPrimitives → DataElab.Temporal.Form noPrimitives
  | .binary .and _ (.alwaysBracket q observation) => .binary .and (.state q) (.alwaysBracket q observation)
  | form => form

/-- `certifies` without the state-level gate on `Init`. -/
private def certifiesUngated (input : SpecCallInput) : DataElab.Temporal.Form noPrimitives → Bool
  | .binary .and (.state p) (.alwaysBracket q observation) =>
    input.checkOperand false input.init p && input.checkOperand false input.next q &&
      input.spec.checkObservation input.subscript observation
  | _ => false

/-- **Action-level `Init`, discriminated.** Take `Step(0, 1)` as both
operands and `Next`'s compiled predicate as both predicates: every part of
the check passes except the state-level gate on `Init`, so the form is
rejected only because `Step`'s body is primed. -/
example : certifiesUngated { xInput with init := xInput.next } (nextAsInit xForm) = true ∧
    { xInput with init := xInput.next }.certifies (nextAsInit xForm) = false := by
  certDecide

end CallSpec

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``CallSpec.source_trees, ``CallSpec.x_certified, ``CallSpec.y_certified,
      ``CallSpec.back_certified, ``CallSpec.narrow_certified, ``CallSpec.named_certified,
      ``CallSpec.operand_parts, ``CallSpec.state_callees, ``CallSpec.parts_meanings,
      ``CallSpec.x_formula, ``CallSpec.y_formula, ``CallSpec.back_formula, ``CallSpec.narrow_formula,
      ``CallSpec.actuals_change_safety, ``CallSpec.subscript_changes_safety, ``CallSpec.init_state,
      ``CallSpec.apply_api,
      ``PassReference.SpecCallInput.checkOperand_denote, ``PassReference.SpecCallInput.denoteOperand_call,
      ``PassReference.SpecCallInput.denoteOperand_call_state, ``PassReference.SpecCallInput.certifies_toFormula,
      ``PassReference.CertifiedSpecCall.toFormula_eq, ``PassReference.CertifiedSpecCall.sat_iff,
      ``PassReference.CertifiedSpecCall.sat_stutterInvariant, ``PassReference.lowerSpecCallCertified_fst,
      ``PassReference.SpecCallInput.ofRegistry_of_apply, ``PassReference.SpecCallInput.certifies_ofApply,
      ``PassReference.SpecCallInput.denoteParts_ofApply, ``PassReference.CertifiedSpecApply.toCall,
      ``PassReference.CertifiedSpecApply.toCall_formula, ``PassReference.CertifiedSpecApply.denoteSpecCall_eq] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
