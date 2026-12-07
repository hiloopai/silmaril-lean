module

import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Logic.Temporal.TLA.Elaborator.Thms
-- The kernel reduces the native elaborator on the exported trees.
import all Silmaril.Logic.Temporal.TLA.Elaborator.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote
meta import Lean

/-! # A genuine Quint export with parameterized actions and a fair specification

**Provenance.** [CallFair.qnt](CallFair.qnt) is an original Silmaril fixture.
[CallFair.tla](CallFair.tla) is its **byte-for-byte output** from the pinned
exporter (Quint `95141d4691cce7e60104bdfcbc1d1b074f1cb789`, Apalache 0.62.4),
produced and compared by `check.sh`; its hashes are in
[CallFair.sha256](CallFair.sha256). The existing fixtures and `SHA256SUMS` are
unchanged. The Quint source

```
def start(a: int, b: int): bool = x == a and y == b
action move(u: int, v: int): bool = all { x == u, x' = v, y' = y }
temporal fair = start(0, 0) and always(move(0, 1).orKeep((x, y))) and weakFair(move(0, 1), (x, y))
temporal strong = start(0, 0) and always(move(0, 1).orKeep((x, y))) and strongFair(move(0, 1), (x, y))
```

exports as (units in order)

```
x, y                                                      \* units 0, 1
start(a_17, b_17) == x = a_17 /\ y = b_17                 \* unit 2
move(u_34, v_34) == x = u_34 /\ x' := v_34 /\ y' := y     \* unit 3
init == x = 0 /\ y = 0                                    \* unit 4
step == move(0, 1)                                        \* unit 5
fair ==
  (start(0, 0) /\ []([move(0, 1)]_(<<x, y>>))) /\ WF_(<<x, y>>)(move(0, 1))   \* unit 6
strong ==
  (start(0, 0) /\ []([move(0, 1)]_(<<x, y>>))) /\ SF_(<<x, y>>)(move(0, 1))   \* unit 7
q_init == init                                            \* unit 8
q_step == step                                            \* unit 9
```

* **Exporter shape against the admitted shape.** The export differs textually
  from the authored `CallSpecFair` layout: explicit grouping parentheses, the
  box written `[]([A]_(e))` and fairness subscripts written `WF_(e)`, and
  uid-suffixed parameter names. The `#guard` below shows that the parser
  reads these bytes as exactly the trees of the admitted infix shape
  `Init /\ [][Next]_sub /\ F`, so the unchanged `SpecCallFair` certificate
  applies without any adaptation.
* **Native importer.** `Import.importTemporal` reads this export: the native
  elaborator admits same-module, nonrecursive, first-order definitions and
  elaborates each exact-arity call with constant or state-level actuals
  (`#guard` below). `native_fair_map_iff` and `native_strong_map_iff`: the
  kernel reduces the native elaborator on the exported trees, and its `fair`
  and `strong` hold on a typed behavior read as integer valuations exactly when
  the typed reference holds. `native_fair_iff_certified` and
  `native_strong_iff_certified` then equate the native and certified formulas
  on the corresponding encodings.
* **Kernel.** `fair_certified`, `strong_certified`: the kernel decides the
  certificate checks on the quoted inputs. `fair_map_iff`, `strong_map_iff`:
  on encoded behaviors the certified formulas hold exactly when the typed
  reference behavior over `Nat × Nat` satisfies
  `Start(0, 0) /\ [][Move(0, 1)]_id /\ WF_id(Move(0, 1))` (resp. `SF`), where
  `Start` and `Move` are Lean predicates with the Quint parameters.
* **Independent oracle.** `check.sh` has TLC (in the pinned Apalache
  distribution) check `fair` and `strong` against each other, and requires a
  stuttering violation of `fair` under `INIT q_init NEXT q_step`, matching
  `stuck_safe_not_fair`. TLC is not used by the proofs.
* **Not proved.** The parser, the resolver, the level check, the compiled
  lowering and the Quint exporter are validated on this output only. The
  native theorems are about the exported trees; the `#guard` links them to
  the bytes through the compiled parser.
-/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA

namespace CallFair

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open Surface (Expr ModuleUnit)

meta section

open Lean Elab Term

private def text : String := include_str "CallFair.tla"

private def parsed : TermElabM Surface.Module := do
  let .ok module := Surface.Parser.parseModule text | throwError "parse failed"
  return module

private def emitInput (unit : Nat) : TermElabM Lean.Expr := do
  let .ok ⟨_, _, some certificate⟩ := Quint.lowerSpecCallFairCertified signature "CallFair" (← parsed) unit
    | throwError "no certificate"
  quoteSpecCallFairInput certificate.input

private def emitForm (unit : Nat) : TermElabM Lean.Expr := do
  let .ok ⟨_, _, some certificate⟩ := Quint.lowerSpecCallFairCertified signature "CallFair" (← parsed) unit
    | throwError "no certificate"
  quoteFairClausesForm certificate.input.clauses.length certificate.formula.form

/-- Lower `unit` of `source` through the infix entry point: `some true` with a
certificate, `some false` without, `none` if parsing, resolution or lowering fails. -/
private def status (source : String) (unit : Nat) : Option Bool := do
  let .ok module := Surface.Parser.parseModule source | none
  let .ok ⟨_, _, certificate⟩ := Quint.lowerSpecCallFairCertified signature "CallFair" module unit | none
  return certificate.isSome

/-- The fixture with one exact line replaced, for the controls. -/
private def variant (old new : String) : String := text.replace old new

end

/-! ## The parsed export -/

private def ref (name : String) : Expr := .ref (.operator (.ident name)) [] []
private def bin (op : String) (left right : Expr) : Expr := .infix (.symbol op) left right
private def lit (n : Nat) : Expr := .literal (.natural n)
private def primed (name : String) : Expr := .postfix .prime (ref name)
private def call (name : String) (actuals : List Expr) : Expr :=
  .ref (.operator (.ident name)) (actuals.map .expr) []
private def pair : Expr := .tuple [ref "x", ref "y"]
private def start00 : Expr := call "start" [lit 0, lit 0]
private def move01 : Expr := call "move" [lit 0, lit 1]

private def startTree : Expr := bin "/\\" (bin "=" (ref "x") (ref "a_17")) (bin "=" (ref "y") (ref "b_17"))
private def moveTree : Expr :=
  bin "/\\" (bin "/\\" (bin "=" (ref "x") (ref "u_34")) (bin ":=" (primed "x") (ref "v_34")))
    (bin ":=" (primed "y") (ref "y"))
private def safetyTree : Expr := bin "/\\" start00 (.prefix .always (.action .square move01 pair))
private def fairTree : Expr := bin "/\\" safetyTree (.fairness .weak pair move01)
private def strongTree : Expr := bin "/\\" safetyTree (.fairness .strong pair move01)

private def defn (name : String) (parameters : List String) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name (parameters.map (.ident · 0))) body)

/-- The exported module as trees, all ten units in order. -/
private def exportTrees : Surface.Module where
  name := "CallFair"
  extendsModules := ["Integers", "Sequences", "FiniteSets", "TLC", "Apalache", "Variants"]
  units := [.variables ["x"], .variables ["y"],
    defn "start" ["a_17", "b_17"] startTree, defn "move" ["u_34", "v_34"] moveTree,
    defn "init" [] (bin "/\\" (bin "=" (ref "x") (lit 0)) (bin "=" (ref "y") (lit 0))),
    defn "step" [] move01, defn "fair" [] fairTree, defn "strong" [] strongTree,
    defn "q_init" [] (ref "init"), defn "q_step" [] (ref "step")]

-- The parser reads the whole export as exactly these trees: the exporter's
-- parentheses, `[]([A]_(e))` and `WF_(e)` give the admitted infix shape.
#guard match Surface.Parser.parseModule text with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText exportTrees
  | .error _ => false

private def nativeProfile : Import.Profile := Import.Profile.quintApalache0624 [("x", .int), ("y", .int)]

-- The native importer reads the exported bytes: both specifications are conjunctions
-- of `start(0, 0)`, `[][move(0, 1)]_<<x, y>>` and one fairness clause, and `q_init`
-- and `q_step` import as a state predicate and a step.
#guard match Import.importTemporal nativeProfile.signature nativeProfile.libraries "fair" text,
    Import.importTemporal nativeProfile.signature nativeProfile.libraries "strong" text with
  | .ok (.conj (.conj (.state _) (.alwaysBracket _ _)) (.weakFair _ _)),
    .ok (.conj (.conj (.state _) (.alwaysBracket _ _)) (.strongFair _ _)) => true
  | _, _ => false
#guard (Import.importModule nativeProfile text).isOk

/-! ## Compiled controls -/

private def fairLine : String :=
  "  (start(0, 0) /\\ []([move(0, 1)]_(<<x, y>>))) /\\ WF_(<<x, y>>)(move(0, 1))"

-- Both exported specifications are certified.
#guard status text 6 == some true
#guard status text 7 == some true
-- Neither the action `step` (an alias of a call) nor the state predicate `init` gets a certificate.
#guard status text 5 == none
#guard status text 4 == some false
-- Edited copies of the export (not exporter output): the same reader certifies other
-- actuals, and rejects an inline fairness action and right nesting.
#guard variant fairLine "  (start(0, 0) /\\ []([move(0, 1)]_(<<x, y>>))) /\\ WF_(<<x, y>>)(move(1, 0))" != text
#guard status (variant fairLine "  (start(0, 0) /\\ []([move(0, 1)]_(<<x, y>>))) /\\ WF_(<<x, y>>)(move(1, 0))") 6 ==
  some true
#guard status (variant fairLine "  (start(0, 0) /\\ []([move(0, 1)]_(<<x, y>>))) /\\ WF_(<<x, y>>)(x' = 1)") 6 ==
  some false
#guard status (variant fairLine "  start(0, 0) /\\ ([]([move(0, 1)]_(<<x, y>>)) /\\ WF_(<<x, y>>)(move(0, 1)))") 6 ==
  some false

/-! ## Quoted compiled outputs -/

private noncomputable def fairInput : SpecCallFairInput := by_elab emitInput 6
private noncomputable def fairForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 6
private noncomputable def strongInput : SpecCallFairInput := by_elab emitInput 7
private noncomputable def strongForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm 7

private def root : ModuleId := "CallFair"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def xId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
private def yId : BindingId := .declared ⟨root, [.unit 1, .member 0]⟩
private def body (n : Nat) : Site := ⟨root, [.unit n, .body]⟩
private def operand (site : Site) (i : Nat) : Site := site.child (.operand i)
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

/-- **Exported bytes to quoted input.** The quoted inputs carry exactly the
trees that the `#guard` above shows the parser produced from the export. -/
theorem source_trees :
    fairInput.safety.spec.body = fairTree ∧ strongInput.safety.spec.body = strongTree ∧
    fairInput.safety.callees.map (fun entry => entry.2.2.2) = [startTree, moveTree] :=
  ⟨rfl, rfl, rfl⟩

theorem fair_certified : fairInput.certifies fairForm = true := by decide
theorem strong_certified : strongInput.certifies strongForm = true := by decide

/-- The kernel reads the parts of `fair` from its quoted body: `Init` is the call
`start(0, 0)` (unit 2), `Next` and the one clause's action are the call
`move(0, 1)` (unit 3), the clause is `WF`, and both subscripts are `<<x, y>>`. -/
theorem fair_parts :
    readsAs (SpecCallFairInput.parts fairInput.safety.spec) fairInput ∧
    fairInput.safety.init = callAt (unit 2) (operand (operand (body 6) 0) 0) 0 0 ∧
    fairInput.safety.next =
      callAt (unit 3) (operand (operand (operand (operand (body 6) 0) 1) 0) 0) 0 1 ∧
    fairInput.safety.subscript.map Prod.snd = [.name, .name] ∧
    (fairInput.clauses.map fun c => c.kind matches .weak) = [true] ∧
    (strongInput.clauses.map fun c => c.kind matches .weak) = [false] ∧
    fairInput.clauses.map (·.action) = [callAt (unit 3) (operand (operand (body 6) 1) 1) 0 1] ∧
    fairInput.clauses.map (·.subscript.length) = [2] := by
  decide

/-! ## The typed reference behavior semantics -/

/-- Quint's `start(a, b)` over typed states `(x, y) : Nat × Nat`. -/
def Start (a b : Nat) (s : Nat × Nat) : Prop := s.1 = a ∧ s.2 = b

/-- Quint's `move(u, v)`: `x == u`, `x' = v`, `y' = y`. -/
def Move (u v : Nat) (s t : Nat × Nat) : Prop := s.1 = u ∧ t.1 = v ∧ t.2 = s.2

/-- `start(0, 0) and always(move(0, 1).orKeep((x, y)))`, with the full state as subscript. -/
def Safe : Formula (Nat × Nat) := .conj (.state (Start 0 0)) (.alwaysBracket (Move 0 1) id)

private theorem safe_sat_iff (τ : Behavior (Nat × Nat)) :
    Safe.Sat τ ↔ Start 0 0 (τ 0) ∧ ∀ j, Move 0 1 (τ j) (τ (j + 1)) ∨ τ (j + 1) = τ j := by
  simp only [Safe, Formula.Sat, Formula.Holds, Action.bracket, Action.unchanged, Action.prime,
    Action.current, Nat.zero_le, true_implies, id]

/-! ## Meaning, derived from the general theorems -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def numeral (ops : DataOperations V) (n : Nat) : Meaning V := fun _ _ => ops.numeral n

private def readX : Meaning V := fun current _ => current xId
private def readY : Meaning V := fun current _ => current yId

/-- `start(a, b)`, as the compiled body denotes it. -/
private noncomputable def startWith (B : Booleans V) (a b : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B (B.ofProp (current xId = a current next))
    (B.ofProp (current yId = b current next))

/-- `move(u, v)`, as the compiled body denotes it. -/
private noncomputable def moveWith (B : Booleans V) (u v : Meaning V) : Meaning V :=
  fun current next => Logic.and.eval B
    (Logic.and.eval B (B.ofProp (current xId = u current next)) (B.ofProp (next xId = v current next)))
    (B.ofProp (next yId = current yId))

private noncomputable def start00M : Meaning V := startWith I.booleans (numeral I.data 0) (numeral I.data 0)
private noncomputable def move01M : Meaning V := moveWith I.booleans (numeral I.data 0) (numeral I.data 1)

/-- The meanings of the parts of `fair` and `strong`, computed by `rfl`: the
actuals `0, 0` and `0, 1` are substituted into the exported callee bodies. -/
theorem parts_meanings :
    fairInput.denoteParts I.data I.booleans rigid = some (start00M I, move01M I, [readX, readY],
      [⟨.weak, move01M I, [readX, readY]⟩]) ∧
    strongInput.denoteParts I.data I.booleans rigid = some (start00M I, move01M I, [readX, readY],
      [⟨.strong, move01M I, [readX, readY]⟩]) :=
  ⟨rfl, rfl⟩

private theorem formula_of_certified {input : SpecCallFairInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    {clauses : List (FairMeaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses)) :
    form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses := by
  obtain ⟨_, _, _, _, parts', equal⟩ := SpecCallFairInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem fair_formula : fairForm.toFormula I rigid = fairClausesSpec I.booleans (start00M I) (move01M I)
    [readX, readY] [⟨.weak, move01M I, [readX, readY]⟩] :=
  formula_of_certified I rigid fair_certified (parts_meanings I rigid).1

theorem strong_formula : strongForm.toFormula I rigid = fairClausesSpec I.booleans (start00M I) (move01M I)
    [readX, readY] [⟨.strong, move01M I, [readX, readY]⟩] :=
  formula_of_certified I rigid strong_certified (parts_meanings I rigid).2

/-- A typed state as the valuation whose `x` and `y` are its numerals. -/
noncomputable def encode (p : Nat × Nat) : BindingId → V := fun id =>
  if id = yId then I.data.numeral p.2 else I.data.numeral p.1

private theorem encode_x (p : Nat × Nat) : encode I p xId = I.data.numeral p.1 := by
  simp [encode, xId, yId]
private theorem encode_y (p : Nat × Nat) : encode I p yId = I.data.numeral p.2 := by
  simp [encode]

private theorem move_holds (s t : BindingId → V) :
    I.booleans.holds (move01M I s t) ↔
      (s xId = I.data.numeral 0 ∧ t xId = I.data.numeral 1) ∧ t yId = s yId := by
  simp only [move01M, moveWith, numeral, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

private theorem start_holds (s : BindingId → V) :
    I.booleans.holds (start00M I s s) ↔ s xId = I.data.numeral 0 ∧ s yId = I.data.numeral 0 := by
  simp only [start00M, startWith, numeral, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

variable {I}

private theorem move_encode (distinct : Function.Injective I.data.numeral) (p q : Nat × Nat) :
    I.booleans.holds (move01M I (encode I p) (encode I q)) ↔ Move 0 1 p q := by
  rw [move_holds]
  simp only [encode_x, encode_y, distinct.eq_iff, Move, and_assoc]

private theorem observe_encode (distinct : Function.Injective I.data.numeral) (p q : Nat × Nat) :
    subscriptValue [readX, readY] (encode I q) = subscriptValue [readX, readY] (encode I p) ↔ q = p := by
  simp only [subscriptValue, readX, readY, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    encode_x, encode_y, distinct.eq_iff, Prod.ext_iff]

/-- `⟨move(0, 1)⟩_<<x, y>>` between encoded states is the reference `⟨Move(0, 1)⟩_id`. -/
private theorem step_encode (distinct : Function.Injective I.data.numeral) (p q : Nat × Nat) :
    fairStep I.booleans (move01M I) [readX, readY] (encode I p) (encode I q) ↔
      Action.angle (Move 0 1) id p q := by
  simp only [fairStep, move_encode distinct, ne_eq, observe_encode distinct, Action.angle,
    Action.unchanged, Action.prime, Action.current, id]

/-- `ENABLED ⟨move(0, 1)⟩_<<x, y>>` at an encoded state is `ENABLED ⟨Move(0, 1)⟩_id`.
The kernel successor ranges over every valuation; the reference witness is `(1, y)`. -/
private theorem enabled_encode (distinct : Function.Injective I.data.numeral) (p : Nat × Nat) :
    fairEnabled I.booleans (move01M I) [readX, readY] (encode I p) ↔ (Action.angle (Move 0 1) id).enabled p := by
  constructor
  · rintro ⟨t, step, _⟩
    have hx : p.1 = 0 := by
      have := ((move_holds I _ _).mp step).1.1
      rwa [encode_x, distinct.eq_iff] at this
    refine ⟨(1, p.2), ⟨hx, rfl, rfl⟩, ?_⟩
    simp only [Action.unchanged, Action.prime, Action.current, id, Prod.ext_iff, hx]
    omega
  · rintro ⟨q, step⟩
    exact ⟨encode I q, (step_encode distinct p q).mpr step⟩

/-- The certified safety part on an encoded behavior is the reference `Safe`. -/
private theorem safety_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior (Nat × Nat)) :
    (safety I.booleans (start00M I) (move01M I) [readX, readY]).Sat (τ.map (encode I)) ↔ Safe.Sat τ := by
  rw [safety_sat_iff, safe_sat_iff]
  have observe := observe_encode (I := I) distinct
  simp only [subscriptValue] at observe
  simp only [Behavior.map, start_holds, encode_x, encode_y, distinct.eq_iff, move_encode distinct, observe,
    Start]

private theorem clause_map_iff (distinct : Function.Injective I.data.numeral) (kind : Surface.Fairness)
    (τ : Behavior (Nat × Nat)) :
    ((fairPremise kind fun j => fairEnabled I.booleans (move01M I) [readX, readY] (τ.map (encode I) j)) →
        ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans (move01M I) [readX, readY] (τ.map (encode I) j)
          (τ.map (encode I) (j + 1))) ↔
      ((fairPremise kind fun j => (Action.angle (Move 0 1) id).enabled (τ j)) →
        ∀ i, ∃ j, i ≤ j ∧ Action.angle (Move 0 1) id (τ j) (τ (j + 1))) := by
  simp only [Behavior.map, enabled_encode distinct, step_encode distinct]

/-- **The certified genuine export against the typed reference.** With distinct
numerals, the certified compiled `fair` holds on an encoded behavior exactly
when the typed behavior satisfies `Start(0, 0) /\ [][Move(0, 1)]_id /\ WF_id(Move(0, 1))`. -/
theorem fair_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior (Nat × Nat)) :
    (fairForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      Safe.Sat τ ∧ (Formula.weakFair (Move 0 1) id).Sat τ := by
  rw [fair_formula, fairClausesSpec_sat_iff, List.forall_mem_singleton]
  refine and_congr (safety_map_iff distinct τ) ((clause_map_iff distinct .weak τ).trans ?_)
  rw [Formula.Sat, Formula.holds_weakFair]
  simp only [fairPremise, Nat.zero_le, true_and, true_implies]

/-- The same for the certified `strong` and `SF_id(Move(0, 1))`. -/
theorem strong_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior (Nat × Nat)) :
    (strongForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      Safe.Sat τ ∧ (Formula.strongFair (Move 0 1) id).Sat τ := by
  rw [strong_formula, fairClausesSpec_sat_iff, List.forall_mem_singleton]
  refine and_congr (safety_map_iff distinct τ) ((clause_map_iff distinct .strong τ).trans ?_)
  rw [Formula.Sat, Formula.holds_strongFair]
  simp only [fairPremise, Nat.zero_le, true_implies]

/-! ### Fairness, separated from safety, on typed behaviors -/

/-- `(0, 0)` forever. -/
def stuck : Behavior (Nat × Nat) := fun _ => (0, 0)
/-- `(0, 0)`, then `(1, 0)` forever. -/
def moving : Behavior (Nat × Nat) := fun j => if j = 0 then (0, 0) else (1, 0)

/-- **Safety does not imply fairness, on the genuine export.** Staying at
`(0, 0)` satisfies the reference safety part, so its encoding satisfies the
certified safety part; `move(0, 1)` stays enabled and is never taken, so the
certified `fair` and `strong` reject it (TLC reports the same stuttering
counterexample for `INIT q_init NEXT q_step` against `fair`). Taking the step
once satisfies both. -/
theorem stuck_safe_not_fair (distinct : Function.Injective I.data.numeral) :
    (safety I.booleans (start00M I) (move01M I) [readX, readY]).Sat (stuck.map (encode I)) ∧
    ¬ (fairForm.toFormula I rigid).Sat (stuck.map (encode I)) ∧
    ¬ (strongForm.toFormula I rigid).Sat (stuck.map (encode I)) ∧
    (fairForm.toFormula I rigid).Sat (moving.map (encode I)) ∧
    (strongForm.toFormula I rigid).Sat (moving.map (encode I)) := by
  have safeStuck : Safe.Sat stuck := (safe_sat_iff _).mpr ⟨⟨rfl, rfl⟩, fun _ => .inr rfl⟩
  have safeMoving : Safe.Sat moving := by
    refine (safe_sat_iff _).mpr ⟨⟨rfl, rfl⟩, fun j => ?_⟩
    rcases j with _ | j
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr (by simp [moving])
  have enabledStuck : ∀ j, (Action.angle (Move 0 1) id).enabled (stuck j) := fun _ =>
    ⟨(1, 0), ⟨rfl, rfl, rfl⟩, by simp [Action.unchanged, Action.prime, Action.current, stuck]⟩
  have neverStuck : ∀ j, ¬ Action.angle (Move 0 1) id (stuck j) (stuck (j + 1)) := fun _ h => by
    simp [Action.angle, Move, stuck] at h
  have disabledMoving : ∀ j, ¬ (Action.angle (Move 0 1) id).enabled (moving (j + 1)) := by
    rintro j ⟨_, h, -⟩
    simp [moving, Move] at h
  refine ⟨(safety_map_iff distinct _).mpr safeStuck, ?_, ?_, ?_, ?_⟩
  · rw [fair_map_iff rigid distinct]
    rintro ⟨-, wf⟩
    obtain ⟨j, -, h⟩ := (Formula.holds_weakFair _ _ _ 0).mp wf ⟨0, le_refl _, fun j _ => enabledStuck j⟩ 0
      (le_refl _)
    exact neverStuck j h
  · rw [strong_map_iff rigid distinct]
    rintro ⟨-, sf⟩
    obtain ⟨j, -, h⟩ := (Formula.holds_strongFair _ _ _ 0).mp sf (fun i _ => ⟨i, le_refl _, enabledStuck i⟩) 0
      (le_refl _)
    exact neverStuck j h
  · rw [fair_map_iff rigid distinct]
    exact ⟨safeMoving, (Formula.holds_weakFair _ _ _ 0).mpr fun ⟨i, _, enabled⟩ =>
      absurd (enabled (i + 1) (by omega)) (disabledMoving i)⟩
  · rw [strong_map_iff rigid distinct]
    refine ⟨safeMoving, (Formula.holds_strongFair _ _ _ 0).mpr fun recurrent => ?_⟩
    obtain ⟨j, le, enabled⟩ := recurrent 1 (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact absurd enabled (disabledMoving k)

end Meaning

/-! ## The native import against the typed reference and the certificate -/

section Native

open Elaborator (Observation TemporalFormula)

private abbrev Γ := nativeProfile.signature.scope

/-- The native elaborator's temporal operator `name` on the exported trees. -/
private def native (name : String) : Except Elaborator.Diagnostic (TemporalFormula Γ) :=
  (Elaborator.elaborate nativeProfile.libraries nativeProfile.signature exportTrees).bind
    (·.temporalFormula name)

private def xName : Γ.flex .int := ⟨"x", rfl⟩
private def yName : Γ.flex .int := ⟨"y", rfl⟩
private def xOf (s : Kernel.State Γ) : Int := s .int xName
private def yOf (s : Kernel.State Γ) : Int := s .int yName

/-- The meaning of `start(0, 0)`. -/
private def StartsAt00 (p : Kernel.StatePredicate Γ) : Prop := ∀ ρ s, p.holds ρ s ↔ xOf s = 0 ∧ yOf s = 0
/-- The meaning of `move(0, 1)`. -/
private def Moves01 (a : Kernel.StepPredicate Γ) : Prop :=
  ∀ ρ s t, a.holds ρ (s, t) ↔ (xOf s = 0 ∧ xOf t = 1) ∧ yOf t = yOf s
/-- The meaning of `<<x, y>>`. -/
private def ObservesXY (o : Observation Γ) : Prop := ∀ ρ s, o ρ s = [.inl (xOf s), .inl (yOf s)]

/-- **The native elaboration of the export, by kernel reduction.** Each call
means its callee's body with the actuals bound: `start(0, 0)` is `x = 0 /\ y = 0`,
and both occurrences of `move(0, 1)` are `x = 0 /\ x' = 1 /\ y' = y`. -/
theorem native_shapes :
    (∃ p a o b e, native "fair" = .ok (.conj (.conj (.state p) (.alwaysBracket a o)) (.weakFair b e)) ∧
      StartsAt00 p ∧ Moves01 a ∧ ObservesXY o ∧ Moves01 b ∧ ObservesXY e) ∧
    (∃ p a o b e, native "strong" = .ok (.conj (.conj (.state p) (.alwaysBracket a o)) (.strongFair b e)) ∧
      StartsAt00 p ∧ Moves01 a ∧ ObservesXY o ∧ Moves01 b ∧ ObservesXY e) :=
  ⟨⟨_, _, _, _, _, rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl,
      fun _ _ => rfl⟩,
    ⟨_, _, _, _, _, rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl,
      fun _ _ => rfl⟩⟩

/-- A typed state as the native valuation whose `x` and `y` are its components. -/
def nativeState (p : Nat × Nat) : Kernel.State Γ
  | .int, name => show Int from if name.val = "y" then p.2 else p.1
  | .bool, _ => show Bool from false

private theorem x_nativeState (p : Nat × Nat) : xOf (nativeState p) = p.1 := by
  simp [xOf, nativeState, xName]
private theorem y_nativeState (p : Nat × Nat) : yOf (nativeState p) = p.2 := by
  simp [yOf, nativeState, yName]

variable {a : Kernel.StepPredicate Γ} {o : Observation Γ} (ρ : Kernel.RigidEnv Γ)

private theorem move_native (ha : Moves01 a) (p q : Nat × Nat) :
    a.toAction ρ (nativeState p) (nativeState q) ↔ Move 0 1 p q := by
  change a.holds ρ (nativeState p, nativeState q) ↔ _
  rw [ha]
  simp only [x_nativeState, y_nativeState, Move]
  omega

private theorem observe_native (ho : ObservesXY o) (p q : Nat × Nat) :
    o ρ (nativeState q) = o ρ (nativeState p) ↔ q = p := by
  rw [ho, ho]
  simp only [x_nativeState, y_nativeState, List.cons.injEq, Sum.inl.injEq, and_true, Prod.ext_iff]
  omega

private theorem angle_native (ha : Moves01 a) (ho : ObservesXY o) (p q : Nat × Nat) :
    (a.toAction ρ).angle (o ρ) (nativeState p) (nativeState q) ↔ Action.angle (Move 0 1) id p q := by
  simp only [Action.angle, Action.unchanged, Action.prime, Action.current, id, move_native ρ ha,
    observe_native ρ ho]

/-- Native `ENABLED` ranges over every integer valuation; the reference witness is `(1, y)`. -/
private theorem enabled_native (ha : Moves01 a) (ho : ObservesXY o) (p : Nat × Nat) :
    ((a.toAction ρ).angle (o ρ)).enabled (nativeState p) ↔ (Action.angle (Move 0 1) id).enabled p := by
  constructor
  · rintro ⟨t, step, _⟩
    have hx : p.1 = 0 := by
      have := ((ha ρ _ _).mp step).1.1
      rw [x_nativeState] at this
      omega
    refine ⟨(1, p.2), ⟨hx, rfl, rfl⟩, ?_⟩
    simp only [Action.unchanged, Action.prime, Action.current, id, Prod.ext_iff, hx]
    omega
  · rintro ⟨q, step⟩
    exact ⟨nativeState q, (angle_native ρ ha ho p q).mpr step⟩

private theorem safety_native {p : Kernel.StatePredicate Γ} (hp : StartsAt00 p) (ha : Moves01 a)
    (ho : ObservesXY o) (τ : Behavior (Nat × Nat)) :
    (p.holds ρ (τ.map nativeState 0) ∧ ((TemporalFormula.alwaysBracket a o).toFormula ρ).Sat (τ.map nativeState)) ↔
      Safe.Sat τ := by
  rw [TemporalFormula.sat_alwaysBracket, safe_sat_iff]
  simp only [Behavior.map, hp ρ, x_nativeState, y_nativeState, move_native ρ ha, observe_native ρ ho, Start,
    Int.natCast_eq_zero]

/-- **The native `fair` against the typed reference.** On a typed behavior read
as integer valuations, the natively imported `fair` holds exactly when the
behavior satisfies `Start(0, 0) /\ [][Move(0, 1)]_id /\ WF_id(Move(0, 1))`. -/
theorem native_fair_map_iff : ∃ F, native "fair" = .ok F ∧ ∀ τ : Behavior (Nat × Nat),
    (F.toFormula nativeProfile.signature.noRigid).Sat (τ.map nativeState) ↔
      Safe.Sat τ ∧ (Formula.weakFair (Move 0 1) id).Sat τ := by
  obtain ⟨⟨p, a, o, b, e, eq, hp, ha, ho, hb, he⟩, -⟩ := native_shapes
  refine ⟨_, eq, fun τ => ?_⟩
  rw [← safety_native _ hp ha ho τ]
  refine and_congr Iff.rfl ((TemporalFormula.sat_weakFair b e _ _).trans ?_)
  rw [Formula.Sat, Formula.holds_weakFair]
  simp only [Behavior.map, enabled_native _ hb he, angle_native _ hb he, Nat.zero_le, true_and, true_implies]

/-- The same for the natively imported `strong` and `SF_id(Move(0, 1))`. -/
theorem native_strong_map_iff : ∃ F, native "strong" = .ok F ∧ ∀ τ : Behavior (Nat × Nat),
    (F.toFormula nativeProfile.signature.noRigid).Sat (τ.map nativeState) ↔
      Safe.Sat τ ∧ (Formula.strongFair (Move 0 1) id).Sat τ := by
  obtain ⟨-, ⟨p, a, o, b, e, eq, hp, ha, ho, hb, he⟩⟩ := native_shapes
  refine ⟨_, eq, fun τ => ?_⟩
  rw [← safety_native _ hp ha ho τ]
  refine and_congr Iff.rfl ((TemporalFormula.sat_strongFair b e _ _).trans ?_)
  rw [Formula.Sat, Formula.holds_strongFair]
  simp only [Behavior.map, enabled_native _ hb he, angle_native _ hb he, Nat.zero_le, true_implies]

variable {V : Type} {I : DataElab.Temporal.Interpretation V noPrimitives} (rigid : BindingId → V)

/-- **Native and certified agree.** With distinct numerals, on every typed
behavior the natively imported `fair` holds on its integer reading exactly
when the certified `fair` holds on its encoding. -/
theorem native_fair_iff_certified (distinct : Function.Injective I.data.numeral) :
    ∃ F, native "fair" = .ok F ∧ ∀ τ : Behavior (Nat × Nat),
      (F.toFormula nativeProfile.signature.noRigid).Sat (τ.map nativeState) ↔
        (fairForm.toFormula I rigid).Sat (τ.map (encode I)) := by
  obtain ⟨F, eq, sat⟩ := native_fair_map_iff
  exact ⟨F, eq, fun τ => (sat τ).trans (fair_map_iff rigid distinct τ).symm⟩

/-- The same for `strong`. -/
theorem native_strong_iff_certified (distinct : Function.Injective I.data.numeral) :
    ∃ F, native "strong" = .ok F ∧ ∀ τ : Behavior (Nat × Nat),
      (F.toFormula nativeProfile.signature.noRigid).Sat (τ.map nativeState) ↔
        (strongForm.toFormula I rigid).Sat (τ.map (encode I)) := by
  obtain ⟨F, eq, sat⟩ := native_strong_map_iff
  exact ⟨F, eq, fun τ => (sat τ).trans (strong_map_iff rigid distinct τ).symm⟩

end Native

/-! ## Kernel controls -/

/-- The input with its one clause edited. -/
private def withClause (input : SpecCallFairInput) (edit : FairApplyClause → FairApplyClause) :
    SpecCallFairInput :=
  { input with clauses := input.clauses.map edit }

/-- **An altered action, kind or subscript** is rejected: the fairness actuals
swapped, the call retargeted to `start`, `WF` recorded as `SF` (and the two
certificates do not cross), and the fairness subscript reversed. -/
example : (withClause fairInput fun c => { c with action := callAt (unit 3) (operand (operand (body 6) 1) 1) 1 0 }).certifies
      fairForm = false ∧
    (withClause fairInput fun c => { c with action := callAt (unit 2) (operand (operand (body 6) 1) 1) 0 1 }).certifies
      fairForm = false ∧
    (withClause fairInput fun c => { c with kind := .strong }).certifies fairForm = false ∧
    fairInput.certifies strongForm = false ∧ strongInput.certifies fairForm = false ∧
    (withClause fairInput fun c => { c with subscript := c.subscript.reverse }).certifies fairForm = false ∧
    { fairInput with clauses := [] }.certifies fairForm = false := by
  decide

end CallFair

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``CallFair.source_trees, ``CallFair.fair_certified, ``CallFair.strong_certified,
      ``CallFair.fair_parts, ``CallFair.parts_meanings, ``CallFair.fair_formula, ``CallFair.strong_formula,
      ``CallFair.fair_map_iff, ``CallFair.strong_map_iff, ``CallFair.stuck_safe_not_fair,
      ``CallFair.native_shapes, ``CallFair.native_fair_map_iff, ``CallFair.native_strong_map_iff,
      ``CallFair.native_fair_iff_certified, ``CallFair.native_strong_iff_certified,
      ``PassReference.SpecCallFairInput.certifies_toFormula, ``PassReference.CertifiedSpecCallFair.sat_iff] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
