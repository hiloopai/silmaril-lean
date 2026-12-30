module

import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Lean

/-! # One specification with call operands and fairness: `Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1))`

**Provenance.** [CallSpecFair.tla](CallSpecFair.tla) is an **authored
standalone fixture, not Quint output**. No pinned export is edited:
`SHA256SUMS` and the Quint bytes are unchanged. It was checked only by the
repository's parser and resolver, not by SANY or Apalache. Its units are

```
x, y                                                          \* units 0, 1
Start(a, b) == x = a /\ y = b                                 \* unit 2, state-level
Step(u, v)  == x = u /\ x' := v /\ y' := y                    \* unit 3
Begin(a)    == x' := a /\ y' := 0                             \* unit 4, action-level
Reset       == x = 1 /\ x' := 0 /\ y' := y                    \* unit 5
cycle       == Step(0, 1) \/ Reset                            \* unit 6
fair    == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1))            \* unit 7
strong  == Start(0, 0) /\ [][Step(0, 1)]_<<x, y>> /\ SF_<<x, y>>(Step(0, 1))            \* unit 8
both    == Start(0, 0) /\ [][cycle]_<<x, y>> /\ WF_<<x, y>>(Step(0, 1)) /\ SF_x(Reset)  \* unit 9
bullets ==                                                                              \* unit 10
  /\ Start(0, 0)
  /\ [][Step(0, 1)]_<<x, y>>
  /\ WF_<<x, y>>(Step(0, 1))
```

* **Compiled.** The parser reads the bytes as the authored trees (`#guard`).
  The resolver (`resolveWith .levelSyntax`), the unchanged `lowerFormula` and
  the `SpecCallFairInput` checks run on them; `by_elab` quotes each
  certificate's input and form.
* **Kernel.** `source_trees`: the quoted inputs hold exactly the authored
  trees. The kernel re-reads the parts from the quoted bodies
  (`SpecCallFairInput.parts`, `bulletParts`), decides the checks, and derives
  each formula from the general theorems. `safety_not_fair`: a behavior that
  satisfies the safety part of `fair` and not `fair`; `both_needs_reset`: a
  behavior that satisfies `fair` and the safety part of `both`, and not `both`.
* **Not proved.** The parser, the resolver, the level check and the compiled
  lowering are validated on these outputs only.
-/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA

namespace CallSpecFair

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open Surface (Expr ModuleUnit)

meta section

open Lean Elab Term

private def text : String := include_str "CallSpecFair.tla"

/-- The line of `fair` (unit 7), which the controls replace. -/
private def fairLine : String := "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0, 1))"

/-- The fixture with `fair`'s line replaced. -/
private def variant (line : String) : String := text.replace fairLine line

private def parsed : TermElabM Surface.Module := do
  let .ok module := Surface.Parser.parseModule text | throwError "parse failed"
  return module

private def emitInput (unit : Nat) : TermElabM Lean.Expr := do
  let .ok ⟨_, _, some certificate⟩ := Quint.lowerSpecCallFairCertified signature "CallSpecFair" (← parsed) unit
    | throwError "no certificate"
  quoteSpecCallFairInput certificate.input

private def emitForm (unit : Nat) : TermElabM Lean.Expr := do
  let .ok ⟨_, _, some certificate⟩ := Quint.lowerSpecCallFairCertified signature "CallSpecFair" (← parsed) unit
    | throwError "no certificate"
  quoteFairClausesForm certificate.input.clauses.length certificate.formula.form

private def emitBulletsInput (unit : Nat) : TermElabM Lean.Expr := do
  let .ok ⟨_, _, some certificate⟩ :=
      Quint.lowerSpecCallFairBulletsCertified signature "CallSpecFair" (← parsed) unit
    | throwError "no certificate"
  quoteSpecCallFairInput certificate.input

private def emitBulletsForm (unit : Nat) : TermElabM Lean.Expr := do
  let .ok ⟨_, _, some certificate⟩ :=
      Quint.lowerSpecCallFairBulletsCertified signature "CallSpecFair" (← parsed) unit
    | throwError "no certificate"
  quoteSpecCallFairBulletsForm certificate.input.clauses.length certificate.formula.form

/-- The certificate APIs a status check runs. -/
private inductive Api where
  | infix | bullets | call | apply

/-- Lower `unit` of `source` through `api`: `some true` with a certificate,
`some false` without, `none` if parsing, resolution or lowering fails. -/
private def status (source : String) (unit : Nat := 7) (api : Api := .infix) : Option Bool := do
  let .ok module := Surface.Parser.parseModule source | none
  match api with
  | .infix =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecCallFairCertified signature "CallSpecFair" module unit | none
    return certificate.isSome
  | .bullets =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecCallFairBulletsCertified signature "CallSpecFair" module unit
      | none
    return certificate.isSome
  | .call =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecCallCertified signature "CallSpecFair" module unit | none
    return certificate.isSome
  | .apply =>
    let .ok ⟨_, _, certificate⟩ := Quint.lowerFairApplyCertified signature "CallSpecFair" module unit | none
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
private def start00 : Expr := call "Start" [lit 0, lit 0]
private def step01 : Expr := call "Step" [lit 0, lit 1]

private def startTree : Expr := bin "/\\" (bin "=" (ref "x") (ref "a")) (bin "=" (ref "y") (ref "b"))
private def stepTree : Expr :=
  bin "/\\" (bin "/\\" (bin "=" (ref "x") (ref "u")) (bin ":=" (primed "x") (ref "v")))
    (bin ":=" (primed "y") (ref "y"))
private def beginTree : Expr := bin "/\\" (bin ":=" (primed "x") (ref "a")) (bin ":=" (primed "y") (lit 0))
private def resetTree : Expr :=
  bin "/\\" (bin "/\\" (bin "=" (ref "x") (lit 1)) (bin ":=" (primed "x") (lit 0))) (bin ":=" (primed "y") (ref "y"))
private def fairTree : Expr := bin "/\\" (safetyTree start00 step01 pair) (.fairness .weak pair step01)
private def strongTree : Expr := bin "/\\" (safetyTree start00 step01 pair) (.fairness .strong pair step01)
private def bothTree : Expr :=
  bin "/\\" (bin "/\\" (safetyTree start00 (ref "cycle") pair) (.fairness .weak pair step01))
    (.fairness .strong (ref "x") (ref "Reset"))
private def bulletsTree : Expr :=
  .junction .conjunction [start00, .prefix .always (.action .square step01 pair), .fairness .weak pair step01]

private def defn (name : String) (parameters : List String) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name (parameters.map (.ident · 0))) body)

-- The parser reads the definitions of the fixture as exactly these trees.
#guard match Surface.Parser.parseModule text with
  | .ok parsed => SurfaceSExp.encodeModuleText { parsed with units := parsed.units.drop 2 } ==
      SurfaceSExp.encodeModuleText { parsed with units := [
        defn "Start" ["a", "b"] startTree, defn "Step" ["u", "v"] stepTree, defn "Begin" ["a"] beginTree,
        defn "Reset" [] resetTree, defn "cycle" [] (bin "\\/" step01 (ref "Reset")),
        defn "fair" [] fairTree, defn "strong" [] strongTree, defn "both" [] bothTree,
        defn "bullets" [] bulletsTree] }
  | .error _ => false
#guard variant "fair == Start(1, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0, 1))" != text

/-! ## Compiled controls -/

-- One definition with call operands and fairness: infix with `WF`, `SF`, two clauses
-- (a named `Next` whose body calls, a named fairness action), and the bulleted list.
#guard status text 7 == some true
#guard status text 8 == some true
#guard status text 9 == some true
#guard status text 10 .bullets == some true
-- Each layout has its own reader: the infix entry rejects the list and the list entry the chain.
#guard status text 10 == some false
#guard status text 7 .bullets == some false
-- The earlier entry points: `SpecCall` (safety only) and `FairApply` (`Safe` must be a name)
-- give `fair` no certificate.
#guard status text 7 .call == some false
#guard status text 7 .apply == some false
-- Certified variants: state, `LET` actuals; the fairness subscript `x`; a named fairness
-- action; two clauses.
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(x, y))") == some true
#guard status (variant
  "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(LET q == 0 IN q, 1))") == some true
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_x(Step(0, 1))") == some true
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Reset)") == some true
#guard status (variant
  "fair ==\n  /\\ Start(0, 0)\n  /\\ [][Step(0, 1)]_<<x, y>>\n  /\\ WF_<<x, y>>(Step(0, 1))\n  /\\ SF_x(Reset)") 7
    .bullets == some true
-- Action-level `Init`: the level check rejects `Step(0, 1)`, `Begin(0)` or a primed actual
-- as the left conjunct, in either layout. (The kernel control below separates the
-- certificate's own gate.)
#guard status (variant "fair == Step(0, 1) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0, 1))") == none
#guard status (variant "fair == Begin(0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0, 1))") == none
#guard status (variant "fair == Start(x', 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0, 1))") == none
#guard status (variant
  "fair ==\n  /\\ Step(0, 1)\n  /\\ [][Step(0, 1)]_<<x, y>>\n  /\\ WF_<<x, y>>(Step(0, 1))") 7 .bullets == none
-- Exact arity: a fairness call one argument short does not resolve.
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0))") == none
-- No certificate: a primed fairness actual, an inline fairness action, a named fairness action
-- whose body calls (`cycle`), a higher-order callee, right nesting, no clause, a state
-- conjunct among the clauses, and a clause first.
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(x', 1))") ==
  some false
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(x' = 1)") == some false
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(cycle)") == some false
#guard status (variant
  "Hi(F(_)) == F(x) /\\ x' := 0\n\nfair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Hi(LAMBDA z: z = 0))")
    8 == some false
#guard status (variant "fair == Start(0, 0) /\\ ([][Step(0, 1)]_<<x, y>> /\\ WF_<<x, y>>(Step(0, 1)))") ==
  some false
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>>") == some false
#guard status (variant "fair == Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>> /\\ x = 0 /\\ WF_<<x, y>>(Step(0, 1))") ==
  some false
#guard status (variant "fair == WF_<<x, y>>(Step(0, 1)) /\\ Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>>") ==
  some false
-- The bulleted layout: the box first, no clause, `Init /\ box` or two clauses in one item, and
-- a state item get no certificate.
#guard status (variant
  "fair ==\n  /\\ [][Step(0, 1)]_<<x, y>>\n  /\\ Start(0, 0)\n  /\\ WF_<<x, y>>(Step(0, 1))") 7 .bullets == some false
#guard status (variant "fair ==\n  /\\ Start(0, 0)\n  /\\ [][Step(0, 1)]_<<x, y>>") 7 .bullets == some false
#guard status (variant
  "fair ==\n  /\\ Start(0, 0) /\\ [][Step(0, 1)]_<<x, y>>\n  /\\ WF_<<x, y>>(Step(0, 1))") 7 .bullets == some false
#guard status (variant
  "fair ==\n  /\\ Start(0, 0)\n  /\\ [][Step(0, 1)]_<<x, y>>\n  /\\ WF_<<x, y>>(Step(0, 1)) /\\ SF_x(Reset)") 7
    .bullets == some false
#guard status (variant
  "fair ==\n  /\\ Start(0, 0)\n  /\\ [][Step(0, 1)]_<<x, y>>\n  /\\ x = 0\n  /\\ WF_<<x, y>>(Step(0, 1))") 7
    .bullets == some false

/-! ## Quoted compiled outputs -/

private noncomputable def fairInput : SpecCallFairInput := by_elab emitInput 7
private noncomputable def fairForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 7
private noncomputable def strongInput : SpecCallFairInput := by_elab emitInput 8
private noncomputable def strongForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 8
private noncomputable def bothInput : SpecCallFairInput := by_elab emitInput 9
private noncomputable def bothForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 9
private noncomputable def bulletsInput : SpecCallFairInput := by_elab emitBulletsInput 10
private noncomputable def bulletsForm : DataElab.Temporal.Form noPrimitives := by_elab emitBulletsForm 10

private def root : ModuleId := "CallSpecFair"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def xId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
private def yId : BindingId := .declared ⟨root, [.unit 1, .member 0]⟩
private def body (n : Nat) : Site := ⟨root, [.unit n, .body]⟩
private def operand (site : Site) (i : Nat) : Site := site.child (.operand i)
/-- In a safety part at `base`: `Init`, `Next` and the subscript. -/
private def initAt (base : Site) : Site := operand base 0
private def nextAt (base : Site) : Site := operand (operand (operand base 1) 0) 0
/-- In a clause at `clause`: the action. -/
private def actionAt (clause : Site) : Site := operand clause 1
/-- The call `callee(a, b)` at `site` with numeral actuals. -/
private def callAt (callee : BindingId) (site : Site) (a b : Nat) : FairApplyAction :=
  .call callee [(site.child (.argument 0), .numeral a), (site.child (.argument 1), .numeral b)]

/-- The parts read are the input's: its `Init`, `Next` and box subscript, and
each clause's kind (`WF` or not: `Surface.Fairness` has no `DecidableEq`),
action and subscript, in order. -/
private def readsAs (read : Option (SpecCallParts × List FairApplyClause)) (input : SpecCallFairInput) : Bool :=
  match read with
  | none => false
  | some (parts, clauses) =>
    parts == (input.safety.init, input.safety.next, input.safety.subscript) &&
      (clauses.map fun c => c.kind matches .weak) == (input.clauses.map fun c => c.kind matches .weak) &&
      clauses.map (·.action) == input.clauses.map (·.action) &&
      clauses.map (·.subscript) == input.clauses.map (·.subscript)

/-- **Source to quoted input.** The quoted inputs carry exactly the authored
trees that the `#guard` above shows the parser produced from the bytes. -/
theorem source_trees :
    fairInput.safety.spec.body = fairTree ∧ strongInput.safety.spec.body = strongTree ∧
    bothInput.safety.spec.body = bothTree ∧ bulletsInput.safety.spec.body = bulletsTree ∧
    fairInput.safety.callees.map (fun entry => entry.2.2.2) = [startTree, stepTree, beginTree] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- As in ServiceCycle, let the enclosing declaration's kernel check reduce
-- each closed certificate. Avoid reducing it first in the elaborator or
-- checking it synchronously in a separate auxiliary lemma.
local macro "certDecide" : tactic => `(tactic| run_tac
  Lean.Elab.Tactic.closeMainGoalUsing `certDecide fun goal _ => do
    Lean.Meta.mkDecideProof (← Lean.instantiateMVars goal))

theorem fair_certified : fairInput.certifies fairForm = true := by certDecide
theorem strong_certified : strongInput.certifies strongForm = true := by certDecide
theorem both_certified : bothInput.certifies bothForm = true := by certDecide
theorem bullets_certified : bulletsInput.certifiesBullets bulletsForm = true := by certDecide

/-- The kernel reads the parts from the quoted bodies: in `fair`, `Init` is the
call `Start(0, 0)` and `Next` the call `Step(0, 1)` inside the innermost
conjunction, and the one clause is `WF_<<x, y>>(Step(0, 1))` with its actuals
at the clause's action site; `both` has the named `Next` `cycle` and the
clauses `WF_<<x, y>>(Step(0, 1))` then `SF_x(Reset)`; in the bulleted list,
`Init` and the box are items 0 and 1 and the clause is item 2. Each reader
rejects the other layout. -/
theorem fair_parts :
    readsAs (SpecCallFairInput.parts fairInput.safety.spec) fairInput ∧
    fairInput.safety.init = callAt (unit 2) (initAt (operand (body 7) 0)) 0 0 ∧
    fairInput.safety.next = callAt (unit 3) (nextAt (operand (body 7) 0)) 0 1 ∧
    fairInput.safety.subscript.map Prod.snd = [.name, .name] ∧
    (fairInput.clauses.map fun c => c.kind matches .weak) = [true] ∧
    fairInput.clauses.map (·.action) = [callAt (unit 3) (actionAt (operand (body 7) 1)) 0 1] ∧
    fairInput.clauses.map (·.subscript) =
      [[(operand (operand (operand (body 7) 1) 0) 0, .name), (operand (operand (operand (body 7) 1) 0) 1, .name)]] := by
  certDecide

theorem other_parts :
    readsAs (SpecCallFairInput.parts strongInput.safety.spec) strongInput ∧
    (strongInput.clauses.map fun c => c.kind matches .weak) = [false] ∧
    readsAs (SpecCallFairInput.parts bothInput.safety.spec) bothInput ∧
    bothInput.safety.next = .named (unit 6) ∧
    (bothInput.clauses.map fun c => c.kind matches .weak) = [true, false] ∧
    (bothInput.clauses.map (·.action)) =
      [callAt (unit 3) (actionAt (operand (operand (body 9) 0) 1)) 0 1, .named (unit 5)] ∧
    (bothInput.clauses.map (·.subscript.length)) = [2, 1] := by
  certDecide

theorem bullets_parts :
    readsAs (SpecCallFairInput.bulletParts bulletsInput.safety.spec) bulletsInput ∧
    bulletsInput.safety.init = callAt (unit 2) (initAt (body 10)) 0 0 ∧
    bulletsInput.safety.next = callAt (unit 3) (nextAt (body 10)) 0 1 ∧
    (bulletsInput.clauses.map fun c => c.action) = [callAt (unit 3) (actionAt (operand (body 10) 2)) 0 1] ∧
    (SpecCallFairInput.parts bulletsInput.safety.spec).isNone ∧
    (SpecCallFairInput.bulletParts fairInput.safety.spec).isNone := by
  certDecide

/-- The delegated safety reader: `fair`'s innermost conjunction is read by
`SpecCallInput.partsAt`, which at a body is `SpecCallInput.parts`. -/
theorem safety_reader :
    SpecCallInput.partsAt fairInput.safety.spec (operand (body 7) 0) (safetyTree start00 step01 pair) =
      some (fairInput.safety.init, fairInput.safety.next, fairInput.safety.subscript) ∧
    ∀ spec, SpecCallInput.parts spec = SpecCallInput.partsAt spec (spec.home.child .body) spec.body :=
  ⟨by certDecide, SpecCallInput.parts_eq_partsAt⟩

/-! ## Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def numeral (ops : DataOperations V) (n : Nat) : Meaning V := fun _ _ => ops.numeral n

private def readX : Meaning V := fun current _ => current xId
private def readY : Meaning V := fun current _ => current yId

/-- `Start(a, b)`. -/
private noncomputable def startWith (B : Booleans V) (a b : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B (B.ofProp (current xId = a current next))
    (B.ofProp (current yId = b current next))

/-- `Step(u, v)`. -/
private noncomputable def stepWith (B : Booleans V) (u v : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B
    (Logic.and.eval B (B.ofProp (current xId = u current next)) (B.ofProp (next xId = v current next)))
    (B.ofProp (next yId = current yId))

private noncomputable def start00M : Meaning V := startWith I.booleans (numeral I.data 0) (numeral I.data 0)
private noncomputable def step01M : Meaning V := stepWith I.booleans (numeral I.data 0) (numeral I.data 1)

/-- The meanings of `fair`, `strong` and the bulleted list, computed by `rfl`. -/
theorem parts_meanings :
    fairInput.denoteParts I.data I.booleans rigid = some (start00M I, step01M I, [readX, readY],
      [⟨.weak, step01M I, [readX, readY]⟩]) ∧
    strongInput.denoteParts I.data I.booleans rigid = some (start00M I, step01M I, [readX, readY],
      [⟨.strong, step01M I, [readX, readY]⟩]) ∧
    bulletsInput.denoteParts I.data I.booleans rigid = some (start00M I, step01M I, [readX, readY],
      [⟨.weak, step01M I, [readX, readY]⟩]) :=
  ⟨rfl, rfl, rfl⟩

private theorem formula_of_certified {input : SpecCallFairInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    {clauses : List (FairMeaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses)) :
    form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨_, _, _, _, parts', equal⟩ := SpecCallFairInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem fair_formula : fairForm.toFormula I rigid = fairClausesSpec I.booleans (start00M I) (step01M I)
    [readX, readY] [⟨.weak, step01M I, [readX, readY]⟩] :=
  formula_of_certified I rigid fair_certified (parts_meanings I rigid).1

theorem strong_formula : strongForm.toFormula I rigid = fairClausesSpec I.booleans (start00M I) (step01M I)
    [readX, readY] [⟨.strong, step01M I, [readX, readY]⟩] :=
  formula_of_certified I rigid strong_certified (parts_meanings I rigid).2.1

theorem bullets_formula : bulletsForm.toFormula I rigid = callBulletsSpec I.booleans (start00M I) (step01M I)
    [readX, readY] [⟨.weak, step01M I, [readX, readY]⟩] := by
  obtain ⟨_, _, _, _, parts', equal⟩ := SpecCallFairInput.certifiesBullets_toFormula I rigid bullets_certified
  rw [(parts_meanings I rigid).2.2] at parts'
  cases parts'
  exact equal

/-- The bulleted list and the infix `fair` hold on the same behaviors. -/
theorem bullets_iff_fair (σ : Behavior (BindingId → V)) :
    (bulletsForm.toFormula I rigid).Sat σ ↔ (fairForm.toFormula I rigid).Sat σ := by
  rw [bullets_formula, fair_formula]
  exact callBulletsSpec_sat_iff _ _ _ _ _ σ

/-! ### Fairness, separated from safety -/

/-- The behavior whose `x` and `y` take the numerals `fx j` and `fy j` at step `j`. -/
noncomputable def run (fx fy : Nat → Nat) : Behavior (BindingId → V) :=
  fun j id => if id = yId then I.data.numeral (fy j) else I.data.numeral (fx j)

/-- `n` at step 0, then `m` forever. -/
def jump (n m j : Nat) : Nat := if j = 0 then n else m

private theorem run_x (fx fy : Nat → Nat) (j : Nat) : run I fx fy j xId = I.data.numeral (fx j) := by
  simp [run, xId, yId]
private theorem run_y (fx fy : Nat → Nat) (j : Nat) : run I fx fy j yId = I.data.numeral (fy j) := by
  simp [run]

private theorem step_holds (s t : BindingId → V) :
    I.booleans.holds (step01M I s t) ↔
      (s xId = I.data.numeral 0 ∧ t xId = I.data.numeral 1) ∧ t yId = s yId := by
  simp only [step01M, stepWith, numeral, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

private theorem start_holds (s : BindingId → V) :
    I.booleans.holds (start00M I s s) ↔ s xId = I.data.numeral 0 ∧ s yId = I.data.numeral 0 := by
  simp only [start00M, startWith, numeral, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- `x = y = 0` forever. -/
noncomputable def stuck : Behavior (BindingId → V) := run I (fun _ => 0) fun _ => 0
/-- `x = 0, 1, 1, …` with `y = 0`. -/
noncomputable def moving : Behavior (BindingId → V) := run I (jump 0 1) fun _ => 0

private theorem safe_stuck :
    (safety I.booleans (start00M I) (step01M I) [readX, readY]).Sat (stuck I) := by
  rw [safety_sat_iff]
  exact ⟨(start_holds I _).mpr ⟨run_x I _ _ 0, run_y I _ _ 0⟩, fun _ => .inr rfl⟩

private theorem safe_moving :
    (safety I.booleans (start00M I) (step01M I) [readX, readY]).Sat (moving I) := by
  rw [safety_sat_iff]
  refine ⟨(start_holds I _).mpr ⟨run_x I _ _ 0, run_y I _ _ 0⟩, fun j => ?_⟩
  rcases j with _ | j
  · exact .inl ((step_holds I _ _).mpr ⟨⟨run_x I _ _ 0, run_x I _ _ 1⟩, by simp only [moving, run_y]⟩)
  · exact .inr (by simp [moving, jump, readX, readY, run_x, run_y])

/-- At `x = 0`, `Step(0, 1)` is enabled and changes `<<x, y>>`. -/
private theorem enabled_zero (distinct : Function.Injective I.data.numeral) (s : BindingId → V)
    (hx : s xId = I.data.numeral 0) :
    fairEnabled I.booleans (step01M I) [readX, readY] s := by
  refine ⟨fun id => if id = xId then I.data.numeral 1 else s id, (step_holds I _ _).mpr ⟨⟨hx, by simp⟩, ?_⟩, ?_⟩
  · simp [xId, yId]
  · intro h
    simp only [subscriptValue, List.map_cons, List.map_nil, readX, readY, List.cons.injEq] at h
    simp only [ite_true, hx] at h
    exact absurd (distinct h.1) (by decide)

/-- **Safety does not imply fairness.** Staying at `x = y = 0` satisfies the
safety part `Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>` of `fair` (every step
stutters), and violates `fair`: `Step(0, 1)` stays enabled and is never taken.
`x = 0, 1, 1, …` satisfies `fair` (after the step, `Step(0, 1)` is disabled).
The bulleted list agrees on both behaviors. -/
theorem safety_not_fair (distinct : Function.Injective I.data.numeral) :
    (safety I.booleans (start00M I) (step01M I) [readX, readY]).Sat (stuck I) ∧
    ¬ (fairForm.toFormula I rigid).Sat (stuck I) ∧ ¬ (bulletsForm.toFormula I rigid).Sat (stuck I) ∧
    (fairForm.toFormula I rigid).Sat (moving I) ∧ (bulletsForm.toFormula I rigid).Sat (moving I) := by
  have notStuck : ¬ (fairForm.toFormula I rigid).Sat (stuck I) := by
    rw [fair_formula, fairClausesSpec_sat_iff]
    rintro ⟨-, clauses⟩
    obtain ⟨j, -, -, change⟩ := clauses _ (List.mem_singleton_self _)
      ⟨0, fun j _ => enabled_zero I distinct _ (run_x I _ _ j)⟩ 0
    exact change rfl
  have fairMoving : (fairForm.toFormula I rigid).Sat (moving I) := by
    rw [fair_formula, fairClausesSpec_sat_iff]
    refine ⟨safe_moving I, fun clause mem premise => ?_⟩
    rw [List.mem_singleton] at mem
    subst mem
    obtain ⟨i, enabled⟩ := premise
    obtain ⟨t, step, -⟩ := enabled (i + 1) (by omega)
    have := ((step_holds I _ _).mp step).1.1
    simp only [moving, run_x, jump, Nat.add_one_ne_zero, ite_false] at this
    exact absurd (distinct this) (by decide)
  exact ⟨safe_stuck I, notStuck, fun h => notStuck ((bullets_iff_fair I rigid _).mp h), fairMoving,
    (bullets_iff_fair I rigid _).mpr fairMoving⟩

/-- `SF` implies `WF` on the same parts, so `strong` implies `fair`, and
`strong` also rejects `stuck`. -/
theorem strong_implies_fair (σ : Behavior (BindingId → V)) (sat : (strongForm.toFormula I rigid).Sat σ) :
    (fairForm.toFormula I rigid).Sat σ := by
  rw [strong_formula, fairClausesSpec_sat_iff] at sat
  rw [fair_formula, fairClausesSpec_sat_iff]
  refine ⟨sat.1, fun clause mem premise => ?_⟩
  rw [List.mem_singleton] at mem
  subst mem
  obtain ⟨i, enabled⟩ := premise
  exact sat.2 ⟨.strong, step01M I, [readX, readY]⟩ (List.mem_singleton_self _)
    fun k => ⟨max i k, Nat.le_max_right _ _, enabled _ (Nat.le_max_left _ _)⟩

/-! ### A second clause, separated -/

/-- `Reset`. -/
private noncomputable def resetM : Meaning V := fun current next => Logic.and.eval I.booleans
  (Logic.and.eval I.booleans (I.booleans.ofProp (current xId = I.data.numeral 1))
    (I.booleans.ofProp (next xId = I.data.numeral 0)))
  (I.booleans.ofProp (next yId = current yId))

/-- `cycle == Step(0, 1) \/ Reset`: the call and the expanded name. -/
private noncomputable def cycleM : Meaning V := fun current next =>
  Logic.or.eval I.booleans (step01M I current next) (resetM I current next)

set_option maxRecDepth 8192 in
/-- `both`'s meanings, computed by `rfl`: the named `Next` with its call, and
the clauses `WF_<<x, y>>(Step(0, 1))` and `SF_x(Reset)`. The expansion of the
named `Next` and `Reset` needs a deeper recursion than the default. -/
theorem both_meanings :
    bothInput.denoteParts I.data I.booleans rigid = some (start00M I, cycleM I, [readX, readY],
      [⟨.weak, step01M I, [readX, readY]⟩, ⟨.strong, resetM I, [readX]⟩]) :=
  rfl

theorem both_formula : bothForm.toFormula I rigid = fairClausesSpec I.booleans (start00M I) (cycleM I)
    [readX, readY] [⟨.weak, step01M I, [readX, readY]⟩, ⟨.strong, resetM I, [readX]⟩] :=
  formula_of_certified I rigid both_certified (both_meanings I rigid)

private theorem reset_holds (s t : BindingId → V) :
    I.booleans.holds (resetM I s t) ↔
      (s xId = I.data.numeral 1 ∧ t xId = I.data.numeral 0) ∧ t yId = s yId := by
  simp only [resetM, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- **The second clause matters.** `x = 0, 1, 1, …` satisfies `fair` and the
safety part `Start(0, 0) /\ [][cycle]_<<x, y>>` of `both`, and its first
clause, but violates `both`: at `x = 1`, `Reset` stays enabled and changes `x`,
and is never taken, so `SF_x(Reset)` fails. -/
theorem both_needs_reset (distinct : Function.Injective I.data.numeral) :
    (fairForm.toFormula I rigid).Sat (moving I) ∧
    (safety I.booleans (start00M I) (cycleM I) [readX, readY]).Sat (moving I) ∧
    ¬ (bothForm.toFormula I rigid).Sat (moving I) := by
  have movingX : ∀ j, moving I (j + 1) xId = I.data.numeral 1 := fun j => by
    simp only [moving, run_x, jump, Nat.add_one_ne_zero, ite_false]
  refine ⟨(safety_not_fair I rigid distinct).2.2.2.1, ?_, ?_⟩
  · rw [safety_sat_iff]
    refine ⟨(start_holds I _).mpr ⟨run_x I _ _ 0, run_y I _ _ 0⟩, fun j => ?_⟩
    rcases j with _ | j
    · refine .inl ?_
      simp only [cycleM, step01M, stepWith, resetM, numeral, eval_ofProp, Booleans.holds_ofProp, Logic.holds]
      exact .inl ⟨⟨run_x I _ _ 0, run_x I _ _ 1⟩, by simp only [moving, run_y]⟩
    · exact .inr (by simp [moving, jump, readX, readY, run_x, run_y])
  · rw [both_formula, fairClausesSpec_sat_iff]
    rintro ⟨-, clauses⟩
    have enabled : ∀ j, fairEnabled I.booleans (resetM I) [readX] (moving I (j + 1)) := fun j => by
      refine ⟨fun id => if id = xId then I.data.numeral 0 else moving I (j + 1) id,
        (reset_holds I _ _).mpr ⟨⟨movingX j, by simp⟩, ?_⟩, ?_⟩
      · simp [xId, yId]
      · intro h
        simp only [subscriptValue, List.map_cons, List.map_nil, readX, List.cons.injEq, ite_true,
          movingX] at h
        exact absurd (distinct h.1) (by decide)
    obtain ⟨j, -, step, change⟩ := clauses ⟨.strong, resetM I, [readX]⟩ (by simp)
      (fun i => ⟨i + 1, by omega, enabled i⟩) 0
    rcases j with _ | j
    · have := ((reset_holds I _ _).mp step).1.1
      simp only [moving, run_x, jump, ite_true] at this
      exact absurd (distinct this) (by decide)
    · exact change (by simp only [subscriptValue, List.map_cons, List.map_nil, readX, movingX])

end Meaning

/-! ## Kernel controls -/

/-- The input with its one clause edited. -/
private def withClause (input : SpecCallFairInput) (edit : FairApplyClause → FairApplyClause) :
    SpecCallFairInput :=
  { input with clauses := input.clauses.map edit }

/-- **An altered action** is rejected: the actuals swapped, the call retargeted
to `Start`, or the named `Reset` in place of the call. -/
example : (withClause fairInput fun c => { c with action := callAt (unit 3) (actionAt (operand (body 7) 1)) 1 0 }).certifies
      fairForm = false ∧
    (withClause fairInput fun c => { c with action := callAt (unit 2) (actionAt (operand (body 7) 1)) 0 1 }).certifies
      fairForm = false ∧
    (withClause fairInput fun c => { c with action := .named (unit 5) }).certifies fairForm = false := by
  certDecide

/-- **The clause kind** is checked: `WF` recorded as `SF` is rejected, and the
`fair` and `strong` certificates do not cross. -/
example : (withClause fairInput fun c => { c with kind := .strong }).certifies fairForm = false ∧
    (withClause strongInput fun c => { c with kind := .weak }).certifies strongForm = false ∧
    fairInput.certifies strongForm = false ∧ strongInput.certifies fairForm = false := by
  certDecide

/-- **A wrong subscript** is rejected: the fairness subscript reversed or
shortened, and the box subscript reversed. -/
example : (withClause fairInput fun c => { c with subscript := c.subscript.reverse }).certifies fairForm = false ∧
    (withClause fairInput fun c => { c with subscript := c.subscript.take 1 }).certifies fairForm = false ∧
    { fairInput with safety := { fairInput.safety with subscript := fairInput.safety.subscript.reverse } }.certifies
      fairForm = false := by
  certDecide

/-- Clauses and layouts: a dropped or duplicated clause, the clauses of `both`
reversed, crossing between `fair` and `both`, and a form of the other layout
under each walk are rejected. -/
example : { fairInput with clauses := [] }.certifies fairForm = false ∧
    { fairInput with clauses := fairInput.clauses ++ fairInput.clauses }.certifies fairForm = false ∧
    { bothInput with clauses := bothInput.clauses.reverse }.certifies bothForm = false ∧
    fairInput.certifies bothForm = false ∧ bothInput.certifies fairForm = false ∧
    fairInput.certifies bulletsForm = false ∧ bulletsInput.certifiesBullets fairForm = false := by
  certDecide

/-- The check reads a compiled form against the input it is given, and `fair`
and the list compile to the same predicates and observations (literals and
variable reads lower to the same terms at any site), so each layout's input
checks the other layout's form under its own walk. The readers keep them
apart: `fair_parts` shows that the infix reader rejects the list body and the
bulleted reader the infix body, so neither input is selected for the other
definition. -/
example : fairInput.certifiesBullets bulletsForm = true ∧ bulletsInput.certifies fairForm = true := by
  certDecide

/-- The compiled form with `Next`'s predicate also as `Init`. -/
private def nextAsInit : DataElab.Temporal.Form noPrimitives → DataElab.Temporal.Form noPrimitives
  | .binary .and (.binary .and _ (.alwaysBracket q observation)) clause =>
    .binary .and (.binary .and (.state q) (.alwaysBracket q observation)) clause
  | form => form

/-- The one-clause check without the state-level gate on `Init`. -/
private def certifiesUngated (input : SpecCallFairInput) : DataElab.Temporal.Form noPrimitives → Bool
  | .binary .and (.binary .and (.state p) (.alwaysBracket q observation)) (.fairness kind a fairObservation) =>
    match input.clauses with
    | [clause] =>
      input.safety.checkOperand false input.safety.init p && input.safety.checkOperand false input.safety.next q &&
        input.safety.spec.checkObservation input.safety.subscript observation &&
        input.fair.certifiesClause clause kind a fairObservation
    | _ => false
  | _ => false

/-- **Action-level `Init`, discriminated.** Take `Step(0, 1)` as both operands
and `Next`'s compiled predicate as both predicates: every part of the check,
the clause included, passes except the state-level gate on `Init`, so the form
is rejected only because `Step`'s body is primed. -/
example : certifiesUngated { fairInput with safety := { fairInput.safety with init := fairInput.safety.next } }
      (nextAsInit fairForm) = true ∧
    { fairInput with safety := { fairInput.safety with init := fairInput.safety.next } }.certifies
      (nextAsInit fairForm) = false := by
  certDecide

end CallSpecFair

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``CallSpecFair.source_trees, ``CallSpecFair.fair_certified, ``CallSpecFair.strong_certified,
      ``CallSpecFair.both_certified, ``CallSpecFair.bullets_certified, ``CallSpecFair.fair_parts, ``CallSpecFair.other_parts, ``CallSpecFair.bullets_parts,
      ``CallSpecFair.safety_reader, ``CallSpecFair.parts_meanings, ``CallSpecFair.fair_formula,
      ``CallSpecFair.strong_formula, ``CallSpecFair.bullets_formula, ``CallSpecFair.bullets_iff_fair,
      ``CallSpecFair.safety_not_fair, ``CallSpecFair.strong_implies_fair,
      ``CallSpecFair.both_meanings, ``CallSpecFair.both_formula, ``CallSpecFair.both_needs_reset,
      ``PassReference.SpecCallInput.parts_eq_partsAt, ``PassReference.SpecCallFairInput.fair_calls,
      ``PassReference.SpecCallFairInput.fair_actions, ``PassReference.SpecCallFairInput.certifiesRev_nil,
      ``PassReference.SpecCallFairInput.certifies_toFormula, ``PassReference.CertifiedSpecCallFair.toFormula_eq,
      ``PassReference.CertifiedSpecCallFair.sat_iff, ``PassReference.CertifiedSpecCallFair.sat_stutterInvariant,
      ``PassReference.CertifiedSpecCallFair.sat_safety, ``PassReference.lowerSpecCallFairCertified_fst,
      ``PassReference.callBulletsSpec_sat_iff, ``PassReference.SpecCallFairInput.certifiesBullets_toFormula,
      ``PassReference.CertifiedSpecCallFairBullets.toFormula_eq,
      ``PassReference.CertifiedSpecCallFairBullets.sat_iff,
      ``PassReference.CertifiedSpecCallFairBullets.sat_stutterInvariant,
      ``PassReference.lowerSpecCallFairBulletsCertified_fst,
      ``PassReference.FairApplyInput.certifiesClause_toFormula,
      ``PassReference.FairApplyInput.certifiesItems_toFormula] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
