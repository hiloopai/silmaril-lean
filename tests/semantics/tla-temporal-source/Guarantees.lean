module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! Parsed guarantees `F -+-> G` (Specifying Systems §§10.7, 16.2.4).

`lowerGuarantee` admits a definition whose body is the resolved built-in `-+->`
and lowers each operand as a formula. Its denotation is `guarantees`: `F ⇒ G`
holds, and for every `n`, including the empty prefix `n = 0`, if some behavior of
full valuations agrees with the first `n` states and satisfies `F`, then some
behavior agrees with the first `n + 1` states and satisfies `G`. The fixture
source is `guarantees/Guarantees.tla`; the controls are the other modules there. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.Guarantees

open DataElab DataElab.Temporal Resolution Behavior

private meta abbrev signature : ExternalSignature := fun _ => none
private meta def directory : System.FilePath := "tests/semantics/tla-temporal-source/guarantees"

meta section

open Lean

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic

private def parseFile (name : String) : IO Surface.Module := do
  let text ← IO.FS.readFile (directory / (name ++ ".tla"))
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def single (name : String) : IO CheckedRegistry := do
  let source ← parseFile name
  IO.ofExcept ((resolveWith .levelSyntax [("root", .parsed source [])] "root").mapError reprStr)

private def bindingOf (registry : CheckedRegistry) (name : String) : IO BindingId := do
  let some binding := (registry.moduleAt "root").bind (·.bindingAt (.ident name))
    | throw (IO.userError s!"missing definition {name}")
  return binding.id

private def fixture : IO CheckedRegistry := single "Guarantees"

private def lowerFixture (name : String) :
    IO (Except Temporal.Diagnostic (CheckedGuarantee signature)) := do
  let registry ← fixture
  return lowerGuarantee registry [] signature 32 (← bindingOf registry name)

private def lowerFixtureFormula (name : String) :
    IO (Except Temporal.Diagnostic (CheckedFormula signature)) := do
  let registry ← fixture
  return lowerFormula registry [] signature 32 (← bindingOf registry name)

private partial def quoteData (term : DataElab.Term signature) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields =>
    mkAppN (mkConst ctor) (#[mkConst ``signature, mkConst ``Fragment.core] ++ fields)
  match term with
  | .flexible id => return node ``DataElab.Term.flexible #[toExpr id]
  | .boolean value => return node ``DataElab.Term.boolean #[toExpr value]
  | .eq neg l r => return node ``DataElab.Term.eq #[toExpr neg, ← quoteData l, ← quoteData r]
  | _ => throwError "unexpected fixture data term: {reprStr term}"

private def quoteChecked (e : ScopedExpr signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePred : Predicate signature → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteChecked e]
  | _ => throwError "unexpected fixture predicate"

private partial def quoteForm : Form signature → Elab.Term.TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePred p]
  | .always p => do Meta.mkAppM ``Form.always #[← quoteForm p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm p, ← quoteForm q]
  | .leadsTo p q => do Meta.mkAppM ``Form.leadsTo #[← quoteForm p, ← quoteForm q]
  | _ => throwError "unexpected fixture temporal form"

private def emitFormula (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← lowerFixtureFormula name with
  | .ok formula => quoteForm formula.form
  | .error problem => throwError "{name}: {reprStr problem}"

/-- Quote the assumption (`left`) or guarantee operand of a lowered `-+->`. -/
private def emitOperand (name : String) (left : Bool) : Elab.Term.TermElabM Lean.Expr := do
  match ← lowerFixture name with
  | .ok g => quoteForm (if left then g.assumption else g.guarantee)
  | .error problem => throwError "{name}: {reprStr problem}"

end

/-! ## Controls on admission -/

private meta def contractSite (unit : Nat) : Site := ⟨"root", [.unit unit, .body]⟩

open Lean in
run_cmd do
  -- Every top-level `-+->` definition lowers as a guarantee.
  for name in ["Contract", "Unicode", "Initial", "Vacuous", "Valid"] do
    let .ok _ ← lowerFixture name | throwError "{name} did not lower as a guarantee"
  -- `lowerFormula` keeps rejecting `-+->`, at the top or nested in a formula.
  let .error (.unsupportedFormula site) ← lowerFixtureFormula "Contract"
    | throwError "lowerFormula admitted a guarantee"
  unless site = contractSite 3 do throwError "unexpected site {reprStr site}"
  let .error (.unsupportedFormula site) ← lowerFixtureFormula "Nested"
    | throwError "lowerFormula admitted a nested guarantee"
  unless site = ⟨"root", [.unit 10, .body, .operand 1]⟩ do throwError "unexpected site {reprStr site}"
  -- `lowerGuarantee` admits only a body whose head is the resolved `-+->`.
  for (name, unit) in [("Nested", 10), ("LeadsTo", 6), ("Implication", 7), ("Env", 1)] do
    let .error (.unsupportedFormula site) ← lowerFixture name
      | throwError "{name} lowered as a guarantee"
    unless site = contractSite unit do throwError "{name}: unexpected site {reprStr site}"

open Lean in
run_cmd do
  -- Pinned SANY rejects an action-level operand of `-+->`; so does the shared checker.
  for (name, operand) in [("GuaranteeAction", 0), ("GuaranteeActionRight", 1)] do
    let registry ← single name
    let origin : Site := ⟨"root", [.unit 1, .body, .operand operand]⟩
    let .error (.levels ⟨site, .failedRequirement requirement⟩) :=
        lowerGuarantee registry [] signature 32 (← bindingOf registry "Bad")
      | throwError "{name}: expected a level rejection"
    unless site = origin && requirement = ⟨origin, .nonAction (.fixed .action)⟩ do
      throwError "{name}: unexpected requirement {reprStr requirement}"
  -- The prefix extensions quantify over whole behaviors of the target space, so
  -- INSTANCE replay of `-+->` is rejected rather than substituted.
  let inner ← parseFile "GuaranteeInner"
  let host ← parseFile "GuaranteeHost"
  let registry ← IO.ofExcept ((resolveWith .instanceSyntax
    [("root", .parsed host [("GuaranteeInner", "inner")]), ("inner", .parsed inner [])]
    "root").mapError reprStr)
  for lowered in [(lowerGuarantee registry [] signature 32 (← bindingOf registry "Replayed")).map (fun _ => ()),
      (lowerFormula registry [] signature 32 (← bindingOf registry "Replayed")).map (fun _ => ())] do
    let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) := lowered
      | throwError "instance replay of a guarantee was not rejected"
    unless origin = ⟨"inner", [.unit 1, .body]⟩ do
      throwError "unexpected replay origin {reprStr origin}"

/-! ## Parsed denotations -/

private noncomputable def env : Form signature := by_elab emitFormula "Env"
private noncomputable def sys : Form signature := by_elab emitFormula "Sys"
private noncomputable def contractLeft : Form signature := by_elab emitOperand "Contract" true
private noncomputable def contractRight : Form signature := by_elab emitOperand "Contract" false
private noncomputable def unicodeLeft : Form signature := by_elab emitOperand "Unicode" true
private noncomputable def unicodeRight : Form signature := by_elab emitOperand "Unicode" false
private noncomputable def initialLeft : Form signature := by_elab emitOperand "Initial" true
private noncomputable def initialRight : Form signature := by_elab emitOperand "Initial" false
private noncomputable def vacuousLeft : Form signature := by_elab emitOperand "Vacuous" true
private noncomputable def vacuousRight : Form signature := by_elab emitOperand "Vacuous" false
private noncomputable def validRight : Form signature := by_elab emitOperand "Valid" false
private noncomputable def leadsTo : Form signature := by_elab emitFormula "LeadsTo"
private noncomputable def implication : Form signature := by_elab emitFormula "Implication"
private noncomputable def validLeft : Form signature := by_elab emitOperand "Valid" true

/-- Each operand is the lowered body of its own definition, and `⇸` is `-+->`. -/
theorem contract_eq : contractLeft = env ∧ contractRight = sys := ⟨rfl, rfl⟩
theorem unicode_eq : unicodeLeft = env ∧ unicodeRight = sys := ⟨rfl, rfl⟩
theorem vacuous_eq : vacuousRight = sys ∧ validRight = sys := ⟨rfl, rfl⟩
theorem implication_eq : implication = .binary .implies env sys := rfl
theorem leadsTo_eq : leadsTo = .leadsTo initialLeft initialRight := rfl

private def x : BindingId := .declared ⟨"root", [.unit 0, .member 0]⟩
private def y : BindingId := .declared ⟨"root", [.unit 0, .member 1]⟩

private def booleans : Booleans Bool := ⟨true, false, (· = true), rfl, by decide, fun _ _ => false⟩

private noncomputable def interp (ops : DataOperations Bool) : Interpretation Bool signature :=
  ⟨ops, booleans, fun _ _ h => nomatch h⟩

private abbrev S := State Bool

/-- The satisfaction of a lowered formula under the Boolean carrier. -/
private noncomputable def sat (ops : DataOperations Bool) (p : Form signature) : Behavior S → Prop :=
  (p.toFormula (interp ops) (fun _ => false)).Sat

/-- The parsed `F -+-> G` with these operands, as `CheckedGuarantee.Sat` defines it. -/
private noncomputable def guarantee (ops : DataOperations Bool) (p q : Form signature) :
    Behavior S → Prop :=
  guarantees (sat ops p) (sat ops q)


theorem env_sat (ops : DataOperations Bool) (σ : Behavior S) : sat ops env σ ↔ ∀ n, σ n y = true := by
  simp [sat, env, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Formula.Sat, Formula.Holds,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, Booleans.holds_ofProp, interp]
  simp [booleans, y]

theorem sys_sat (ops : DataOperations Bool) (σ : Behavior S) : sat ops sys σ ↔ ∀ n, σ n x = true := by
  simp [sat, sys, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Formula.Sat, Formula.Holds,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, Booleans.holds_ofProp, interp]
  simp [booleans, x]

theorem initialLeft_sat (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops initialLeft σ ↔ σ 0 y = true := by
  simp [sat, initialLeft, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Formula.Sat,
    Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval,
    Booleans.holds_ofProp, interp]
  simp [booleans, y]

theorem initialRight_sat (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops initialRight σ ↔ σ 0 x = true := by
  simp [sat, initialRight, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Formula.Sat,
    Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval,
    Booleans.holds_ofProp, interp]
  simp [booleans, x]

theorem implication_sat (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops implication σ ↔ (sat ops env σ → sat ops sys σ) := by
  rw [implication_eq]
  exact Formula.holds_imp _ _ σ 0

theorem leadsTo_sat (ops : DataOperations Bool) (σ : Behavior S) :
    sat ops leadsTo σ ↔ ∀ j, σ j y = true → ∃ k, j ≤ k ∧ σ k x = true := by
  rw [leadsTo_eq]
  refine (Formula.holds_leadsTo _ _ σ 0).trans (forall_congr' fun j => ?_)
  have hy := initialLeft_sat ops (σ.suffix j)
  have hx := fun k => initialRight_sat ops (σ.suffix k)
  simp only [sat, Formula.sat_suffix, Behavior.suffix, Nat.add_zero] at hy hx
  simp only [Nat.zero_le, true_implies, Form.toFormula, Form.toFormulaWith] at *
  rw [hy]
  exact imp_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => hx k

/-! ## The reference equation on the parsed contract -/

/-- `□P` extends from a prefix iff the prefix satisfies `P` throughout. -/
private theorem prefixSat_always (c : BindingId) (σ : Behavior S) (n : Nat) :
    σ.PrefixSat n (fun τ => ∀ k, τ k c = true) ↔ ∀ i, i < n → σ i c = true := by
  classical
  refine ⟨fun ⟨τ, hτ, h⟩ i hi => hτ i hi ▸ h i, fun h => ?_⟩
  refine ⟨fun i => if i < n then σ i else fun _ => true, fun i hi => by simp [hi], fun k => ?_⟩
  by_cases hk : k < n
  · simp only [hk, ite_true]; exact h k hk
  · simp only [hk, ite_false]

private theorem prefixSat_initial (c : BindingId) (σ : Behavior S) (n : Nat) :
    σ.PrefixSat n (fun τ => τ 0 c = true) ↔ (0 < n → σ 0 c = true) := by
  refine ⟨fun ⟨τ, hτ, h⟩ hn => hτ 0 hn ▸ h, fun h => ?_⟩
  by_cases hn : 0 < n
  · exact ⟨σ, fun _ _ => rfl, h hn⟩
  · exact ⟨fun _ _ => true, fun i hi => absurd (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) hn, rfl⟩

private theorem sat_env_eq (ops : DataOperations Bool) : sat ops env = fun τ => ∀ k, τ k y = true :=
  funext fun σ => propext (env_sat ops σ)

private theorem sat_sys_eq (ops : DataOperations Bool) : sat ops sys = fun τ => ∀ k, τ k x = true :=
  funext fun σ => propext (sys_sat ops σ)

/-- `Env -+-> Sys`: `x` stays `TRUE` at least one state longer than `y` does. -/
theorem contract_iff (ops : DataOperations Bool) (σ : Behavior S) :
    guarantee ops contractLeft contractRight σ ↔ ∀ n, (∀ i, i < n → σ i y = true) → σ n x = true := by
  simp only [guarantee, contract_eq.1, contract_eq.2, sat_env_eq, sat_sys_eq, guarantees,
    prefixSat_always]
  refine ⟨fun h n hy => h.2 n hy n (Nat.lt_succ_self n), fun h => ⟨fun hy k => h k fun i _ => hy i,
    fun n hy i hi => h i fun j hj => hy j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))⟩⟩

/-! ## Distinguishing behaviors -/

private def st (a b : Bool) : S := fun id => if id = x then a else if id = y then b else false

private theorem st_x (a b : Bool) : st a b x = a := by simp [st]
private theorem st_y (a b : Bool) : st a b y = b := by simp [st, x, y]

/-- The environment fails at state 1, then the system at state 2. -/
private def late : Behavior S := fun n => if n = 0 then st true true else if n = 1 then st true false
  else st false false

/-- The environment and the system both fail at state 1. -/
private def same : Behavior S := fun n => if n = 0 then st true true else st false false

/-- The contract holds although `Sys` fails: the system breaks one step after the
environment. So the guarantee does not require every behavior to satisfy `G`. -/
theorem late_contract (ops : DataOperations Bool) :
    guarantee ops contractLeft contractRight late ∧ ¬ sat ops env late ∧ ¬ sat ops sys late := by
  refine ⟨(contract_iff ops late).2 fun n hy => ?_, fun h => ?_, fun h => ?_⟩
  · match n, hy with
    | 0, _ => simp [late, st_x]
    | 1, _ => simp [late, st_x]
    | n + 2, hy => have := hy 1 (by omega); simp [late, st_y] at this
  · have := (env_sat ops late).1 h 1; simp [late, st_y] at this
  · have := (sys_sat ops late).1 h 2; simp [late, st_x] at this

/-- Simultaneous failure: `Env => Sys` holds, since both are false, but `-+->`
fails, since the system did not outlast the environment by one state. -/
theorem same_implication_not_contract (ops : DataOperations Bool) :
    sat ops implication same ∧ ¬ guarantee ops contractLeft contractRight same := by
  refine ⟨(implication_sat ops same).2 fun h => absurd ((env_sat ops same).1 h 1) ?_, fun h => ?_⟩
  · simp [same, st_y]
  · have := (contract_iff ops same).1 h 1 fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [same, st_y]
    simp [same, st_x] at this

/-- The rejected reading in which every extension of a prefix must satisfy the property. -/
private def PrefixAll (σ : Behavior S) (n : Nat) (H : Behavior S → Prop) : Prop :=
  ∀ τ : Behavior S, (∀ i, i < n → τ i = σ i) → H τ

private def guaranteesEvery (F G : Behavior S → Prop) (σ : Behavior S) : Prop :=
  (F σ → G σ) ∧ ∀ n, PrefixAll σ n F → PrefixAll σ (n + 1) G

/-- Under the every-extension reading no finite prefix ever satisfies `□(y = TRUE)`,
so the contract would collapse to `Env => Sys` and admit the simultaneous failure. -/
theorem every_extension_differs (ops : DataOperations Bool) :
    guaranteesEvery (sat ops contractLeft) (sat ops contractRight) same ∧
      ¬ guarantee ops contractLeft contractRight same := by
  classical
  refine ⟨⟨fun h => absurd ((env_sat ops same).1 (contract_eq.1 ▸ h) 1) (by simp [same, st_y]),
    fun n h => ?_⟩, (same_implication_not_contract ops).2⟩
  have := (env_sat ops _).1 (contract_eq.1 ▸ h (fun i => if i < n then same i else st false false)
    fun i hi => by simp [hi]) n
  simp [st_y] at this

/-! ## The empty prefix and leads-to -/

private theorem initial_iff (ops : DataOperations Bool) (σ : Behavior S) :
    guarantee ops initialLeft initialRight σ ↔ σ 0 x = true := by
  have hl : sat ops initialLeft = fun τ => τ 0 y = true := funext fun τ => propext (initialLeft_sat ops τ)
  have hr : sat ops initialRight = fun τ => τ 0 x = true := funext fun τ => propext (initialRight_sat ops τ)
  simp only [guarantee, hl, hr, guarantees, prefixSat_initial]
  exact ⟨fun h => h.2 0 (fun hn => absurd hn (Nat.lt_irrefl 0)) (Nat.succ_pos 0),
    fun h => ⟨fun _ => h, fun _ _ _ => h⟩⟩

/-- `x` holds initially and `y` holds forever after while `x` never does again:
`Initial` holds and `LeadsTo` fails. -/
private def initialOnly : Behavior S := fun n => if n = 0 then st true true else st false true

/-- Neither variable holds initially, and `x` holds from state 1 on. -/
private def lateSystem : Behavior S := fun n => if n = 0 then st false false else st true false

theorem initial_not_leadsTo (ops : DataOperations Bool) :
    guarantee ops initialLeft initialRight initialOnly ∧ ¬ sat ops leadsTo initialOnly := by
  refine ⟨(initial_iff ops _).2 (by simp [initialOnly, st_x]), fun h => ?_⟩
  obtain ⟨k, hk, hx⟩ := (leadsTo_sat ops _).1 h 1 (by simp [initialOnly, st_y])
  simp [initialOnly, st_x, show k ≠ 0 by omega] at hx

/-- The empty prefix decides this case: no prefix of one or more states extends
to `y = TRUE`, but the assumption is satisfiable, so `x = TRUE` must hold initially.
Leads-to and the state-0 implication both hold. -/
theorem empty_prefix (ops : DataOperations Bool) :
    ¬ guarantee ops initialLeft initialRight lateSystem ∧
      (∀ n, ¬ lateSystem.PrefixSat (n + 1) (sat ops initialLeft)) ∧
      sat ops leadsTo lateSystem ∧ (sat ops initialLeft lateSystem → sat ops initialRight lateSystem) := by
  refine ⟨fun h => ?_, fun n ⟨τ, hτ, hy⟩ => ?_, (leadsTo_sat ops _).2 fun j hy => ⟨j + 1, by omega, ?_⟩,
    fun hy => ?_⟩
  · have := (initial_iff ops _).1 h; simp [lateSystem, st_x] at this
  · have := (initialLeft_sat ops τ).1 hy; rw [hτ 0 (Nat.succ_pos n)] at this
    simp [lateSystem, st_y] at this
  · simp [lateSystem, st_x]
  · have := (initialLeft_sat ops _).1 hy; simp [lateSystem, st_y] at this

/-! ## Valid and unsatisfiable assumptions -/

theorem vacuous_all (ops : DataOperations Bool) (σ : Behavior S) :
    guarantee ops vacuousLeft vacuousRight σ := by
  refine guarantees.of_unsat fun τ h => ?_
  simp [sat, vacuousLeft, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Formula.Sat,
    Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, interp] at h
  simp [booleans] at h

theorem valid_iff (ops : DataOperations Bool) (σ : Behavior S) :
    guarantee ops validLeft validRight σ ↔ sat ops sys σ := by
  have h : sat ops validLeft = fun _ => True := funext fun τ => propext (iff_true_intro (by
    simp [sat, validLeft, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Formula.Sat,
      Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Term.eval, interp]
    simp [booleans]))
  simp only [guarantee, h, vacuous_eq.2]
  exact guarantees.true_left_iff

open Lean in
run_cmd do
  let declarations := [``Behavior.prefixSat_zero, ``Behavior.prefixSat_one, ``Behavior.prefixSat_of_le,
    ``Behavior.prefixSat_of_sat, ``Behavior.prefixSat_congr, ``Behavior.closure_of_sat,
    ``Behavior.prefixSat_closure, ``Behavior.closure_closure, ``guarantees.iff, ``guarantees.iff_closure,
    ``guarantees.imp, ``guarantees.closure, ``guarantees.initial, ``guarantees.of_unsat,
    ``guarantees.true_left_iff, ``CheckedGuarantee.sat_iff, ``CheckedGuarantee.sat_iff_closure,
    ``contract_eq, ``unicode_eq, ``vacuous_eq, ``implication_eq, ``leadsTo_eq, ``env_sat, ``sys_sat,
    ``initialLeft_sat, ``initialRight_sat, ``implication_sat, ``leadsTo_sat, ``contract_iff,
    ``late_contract, ``same_implication_not_contract, ``every_extension_differs, ``initial_not_leadsTo,
    ``empty_prefix, ``vacuous_all, ``valid_iff]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} guarantee declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.Guarantees
