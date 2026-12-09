module

public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean

/-! A parsed temporal invariant proof whose initial leaf cites a theorem
imported through a named nullary INSTANCE with constant replacements.

The library proves `Imp == k = 1 => c # 0` from `ASSUME NonZero == c # 0` with
the checked `HAVE` rule. The host instantiates it with `c <- d, k <- j`, so
`I!Imp` is `ASSUME d # 0 PROVE j = 1 => d # 0`, and its initial leaf is
`Init => Inv BY ONLY I!Imp, Fact DEF Init, Inv`, where `Fact` is the host
assumption `d # 0`, `Init` is `x = j` and `Inv` is `x = 1 => d # 0`.

The executable controls below check the reading of the leaf. The kernel part
lowers the statement and both steps from `checkCompanion`, the environment the
citation was replayed in. It quotes them with the citation's view, and builds a
`TemporalInvariant.Certificate`. `certifiedSafety` holds for every citation with
that view. The kernel does not show that such a citation exists: `by_elab`
obtains the view from `certifyLeaf` at elaboration time. `Citation.sound_initial`
gives the initial leaf from evidence that holds at every rigid environment
given the imported goal, so `Fact` cannot replace the goal there. A concrete
model shows that the leaf is not valid without the goal, and that the goal
does not give a changed leaf.

The statement itself also follows from `Fact` alone, since `Fact` makes `Inv`
true, and TLAPS proves `<1>1` by `BY ONLY Fact`. The fixture shows how the
source leaf is discharged through the replayed import. It does not show that
the theorem needs the import. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Examples

open Resolution DataElab DataElab.Temporal TemporalInvariant

meta section

private def moduleSource (name units : String) : String :=
  s!"---- MODULE {name} ----\n{units}\n====\n"

/-- The library of the backlog row: a goal that is not its premise. -/
private def library : String :=
  moduleSource "ImportLib"
    "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Imp == k = 1 => c # 0\n\
     <1> HAVE k = 1\n<1> QED BY ONLY NonZero"

private def imports : ImportMap := [("ImportLib", "ImportLib")]

private def declarations : String :=
  "CONSTANTS d, j\nVARIABLE x\nASSUME Fact == d # 0\nASSUME Other == j # 0\n\
   I == INSTANCE ImportLib WITH c <- d, k <- j\n"

private def definitions : String :=
  "Init == x = j\nInv == x = 1 => d # 0\nNext == x' = x\nSpec ==\n  /\\ Init\n  /\\ [][Next]_x\n"

private def tree : String :=
  "THEOREM Safety == Spec => []Inv\n\
   <1>1. Init => Inv\n  BY ONLY I!Imp, Fact DEF Init, Inv\n\
   <1>2. Inv /\\ [Next]_x => Inv'\n  BY DEF Inv, Next\n\
   <1>3. QED BY <1>1, <1>2 DEF Spec"

private def host : String := declarations ++ definitions ++ tree

/-- Replace the single occurrence of `old`; a missing one makes the control fail. -/
private def edit (text old new : String) : String :=
  match text.splitOn old with
  | [before, after] => before ++ new ++ after
  | _ => "<edit failed>"

private def parse (units : String) : Except String Surface.Module :=
  (Surface.Parser.parseModule (moduleSource "Host" units)).mapError reprStr

private def certifyText (units : String) (label : String := "1") (registry : Registry := [])
    (imports : ImportMap := imports) : Except String (Plan × Citation) := do
  (certifyLeaf library registry imports (← parse units) "Safety" label).mapError reprStr

private def outcome (units : String) (label : String := "1") (registry : Registry := [])
    (imports : ImportMap := imports) : String :=
  match certifyText units label registry imports with
  | .ok _ => "ok"
  | .error diagnostic => " ".intercalate ((diagnostic.splitOn "\n").map (·.trimAscii.toString))

private def accepted (units : String) (label : String := "1") (registry : Registry := [])
    (imports : ImportMap := imports) : Bool :=
  outcome units label registry imports == "ok"

private def rejectedWith (prefix_ : String) (units : String) (label : String := "1")
    (registry : Registry := []) (imports : ImportMap := imports) : Bool :=
  (outcome units label registry imports).startsWith
    s!"Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Diagnostic.{prefix_}"

end

/-! ### The accepted leaf -/

#guard match certifyText host with
  | .ok (plan, citation) =>
    plan.unresolved.isEmpty && plan.theoremUnit == 9 && plan.initial.unit == 10 &&
      plan.preserve.unit == 11 &&
      citation.source == ⟨"1", .initial, true, ["I"], "Imp", 4, [("Fact", 2)],
        .byFacts true ["I!Imp", "Fact"] ["Init", "Inv"]⟩ &&
      citation.imported.host.premises.length == 1 && citation.facts.length == 1 &&
      (plan.leaves.contains (citation.source.label, citation.source.leaf))
  | .error _ => false

-- Without `ONLY` the cited fact still discharges the premise.
#guard accepted (edit host "BY ONLY I!Imp, Fact" "BY I!Imp, Fact")

-- A preservation leaf can cite the same theorem.
#guard match certifyText (edit host "  BY DEF Inv, Next\n" "  BY ONLY I!Imp, Fact DEF Inv, Next\n") "2" with
  | .ok (_, citation) => citation.source.position == .preserve
  | .error _ => false

/-! ### Premise controls

`Fact` must be cited: the bridge uses no module assumption, `USE`d fact or
other premise source that the leaf does not cite. -/

#guard rejectedWith "undischarged 0" (edit host "BY ONLY I!Imp, Fact" "BY ONLY I!Imp")
#guard rejectedWith "undischarged 0" (edit host "BY ONLY I!Imp, Fact" "BY I!Imp")
#guard rejectedWith "undischarged 0"
  (edit (edit host "THEOREM Safety" "USE Fact\nTHEOREM Safety") "BY ONLY I!Imp, Fact" "BY I!Imp")
#guard rejectedWith "undischarged 0" (edit host "BY ONLY I!Imp, Fact" "BY ONLY I!Imp, Other")
-- A cited fact whose folded view keeps a definition needs `DEF`.
#guard rejectedWith "foldedFact"
  (edit host "ASSUME Fact == d # 0" "Premise == d # 0\nASSUME Fact == Premise")
-- A named ASSUME or THEOREM is a definition too.
#guard rejectedWith "foldedFact"
  (edit host "ASSUME Fact == d # 0" "ASSUME Base == d # 0\nASSUME Fact == Base")
#guard rejectedWith "foldedFact"
  (edit host "ASSUME Fact == d # 0" "THEOREM Base == d # 0 OBVIOUS\nASSUME Fact == Base")
#guard accepted
  (edit (edit host "ASSUME Fact == d # 0" "Premise == d # 0\nASSUME Fact == Premise")
    "DEF Init, Inv\n" "DEF Init, Inv, Premise\n")

/-! ### Replacement controls -/

-- Swapped replacements import `ASSUME j # 0 PROVE d = 1 => j # 0`.
#guard rejectedWith "undischarged 0" (edit host "c <- d, k <- j" "c <- j, k <- d")
-- Another constant: the premise is `e # 0`.
#guard rejectedWith "undischarged 0"
  (edit (edit host "CONSTANTS d, j" "CONSTANTS d, j, e") "c <- d, k <- j" "c <- e, k <- j")
-- A constant declared after the INSTANCE is no replacement, explicit or implicit:
-- resolution rejects both before `laterReplacement` is reached.
#guard rejectedWith "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.host"
  (edit (edit host "c <- d, k <- j" "c <- e, k <- j") "Init ==" "CONSTANT e\nInit ==")
#guard rejectedWith "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.host"
  (edit (edit host "c <- d, k <- j" "c <- d") "Init ==" "CONSTANT k\nInit ==")
-- A state variable is not a constant replacement.
#guard rejectedWith
  "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.nonConstantReplacement"
  (edit host "c <- d, k <- j" "c <- x, k <- j")

/-! ### Origin controls -/

-- An instantiated assumption is not a theorem.
#guard rejectedWith
  "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.unknownTheorem"
  (edit host "BY ONLY I!Imp, Fact" "BY ONLY I!NonZero, Fact")
-- A namespace that is not an INSTANCE before the theorem.
#guard rejectedWith "unsupportedFact \"1\" 0" (edit host "BY ONLY I!Imp, Fact" "BY ONLY Init!Imp, Fact")
#guard rejectedWith "unsupportedFact \"1\" 0"
  (edit (edit host "I == INSTANCE ImportLib WITH c <- d, k <- j\n" "")
    "<1>3. QED BY <1>1, <1>2 DEF Spec" "<1>3. QED BY <1>1, <1>2 DEF Spec\n\
      I == INSTANCE ImportLib WITH c <- d, k <- j")
-- A definition is not a host fact.
#guard rejectedWith "unsupportedFact \"1\" 1" (edit host "BY ONLY I!Imp, Fact" "BY ONLY I!Imp, Init")

meta section

/-- A module with a theorem `Imp` of its own, and modules that instantiate the
library publicly and through a LOCAL namespace. -/
private def otherLibrary : Registry :=
  match prepareWithView (moduleSource "OtherLib"
      "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Imp == k = 1 => c # 0 BY NonZero"),
    Surface.Parser.parseModule (moduleSource "Mid"
      "CONSTANT e, f\nK == INSTANCE ImportLib WITH c <- e, k <- f"),
    Surface.Parser.parseModule (moduleSource "PrivateMid"
      "CONSTANT e, f\nLOCAL K == INSTANCE ImportLib WITH c <- e, k <- f") with
  | .ok (_, other), .ok mid, .ok privateMid =>
    [("OtherLib", .parsed other.module []), ("Mid", .parsed mid [("ImportLib", "ImportLib")]),
     ("PrivateMid", .parsed privateMid [("ImportLib", "ImportLib")])]
  | _, _, _ => []

private def nestedImports : ImportMap :=
  [("ImportLib", "ImportLib"), ("OtherLib", "OtherLib"), ("Mid", "Mid"), ("PrivateMid", "PrivateMid")]

end

#guard otherLibrary.length == 3
-- A namespace of another module: the cited `Imp` is not the library's.
#guard rejectedWith
  "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.wrongTarget"
  (edit host "INSTANCE ImportLib WITH" "INSTANCE OtherLib WITH") "1" otherLibrary nestedImports
-- `H!K!Imp` through an exported namespace, and through a LOCAL one.
#guard accepted (edit (edit host "I == INSTANCE ImportLib WITH c <- d, k <- j"
    "H == INSTANCE Mid WITH e <- d, f <- j") "I!Imp" "H!K!Imp") "1" otherLibrary nestedImports
#guard rejectedWith
  "importing (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Diagnostic.privateInstance"
  (edit (edit host "I == INSTANCE ImportLib WITH c <- d, k <- j"
    "H == INSTANCE PrivateMid WITH e <- d, f <- j") "I!Imp" "H!K!Imp") "1" otherLibrary nestedImports

/-! ### Leaf controls -/

-- The citation is on `<1>1`, not on `<1>2`, and there is no step `<1>4`.
#guard rejectedWith "citations \"2\" 0" host "2"
#guard rejectedWith "unknownStep \"4\"" host "4"
#guard rejectedWith "citations \"1\" 2" (edit host "BY ONLY I!Imp, Fact" "BY ONLY I!Imp, I!Imp, Fact")
-- The citation moved to QED leaves `<1>1` without one.
#guard rejectedWith "notLeaf \"1\" (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Leaf.obvious"
  (edit (edit host "  BY ONLY I!Imp, Fact DEF Init, Inv\n" "  OBVIOUS\n")
    "QED BY <1>1, <1>2 DEF" "QED BY <1>1, <1>2, I!Imp, Fact DEF")
-- `OMITTED` and nested leaves are not cited leaves.
#guard rejectedWith "notLeaf \"1\" (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Leaf.omitted"
  (edit host "  BY ONLY I!Imp, Fact DEF Init, Inv\n" "  PROOF OMITTED\n")
#guard rejectedWith "notLeaf \"1\" (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Leaf.structured"
  (edit host "  BY ONLY I!Imp, Fact DEF Init, Inv\n" "  <2>1. QED BY ONLY I!Imp, Fact DEF Init, Inv\n")
-- A changed step goal is not the initial step of `Spec => []Inv`.
#guard rejectedWith "extract (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Diagnostic.initialMismatch"
  (edit host "<1>1. Init => Inv" "<1>1. Init => Next")


/-! ### Kernel transport

The statement and both steps are lowered from `checkCompanion`, the
environment `certifyLeaf` replayed the citation in, and quoted together with
the citation's view. -/

private structure Fixture where
  leaves : List (String × Leaf)
  statement : Form noPrimitives
  initialStep : Form noPrimitives
  preserveStep : Predicate noPrimitives
  init : Predicate noPrimitives
  invariant : Predicate noPrimitives
  next : Predicate noPrimitives
  observation : Observation noPrimitives
  live : List (Form noPrimitives)
  primed : Predicate noPrimitives
  view : View

meta section

open Lean
open Elab.Term (TermElabM)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.ActionBracket
deriving instance ToExpr for Logic
deriving instance ToExpr for Leaf
deriving instance ToExpr for Position
deriving instance ToExpr for Source

private def core (name : Lean.Name) : Lean.Expr :=
  mkApp2 (mkConst name) (mkConst ``noPrimitives) (mkConst ``Fragment.core)

-- This quotation covers the constructors of the fixture's lowered terms.
private partial def quoteTerm (term : Term noPrimitives) : TermElabM Lean.Expr := do
  let node := fun name (args : Array Lean.Expr) => mkAppN (core name) args
  match term with
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .numeral value => return node ``Term.numeral #[toExpr value]
  | .eq negated left right => return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic op left right => return node ``Term.logic #[toExpr op, ← quoteTerm left, ← quoteTerm right]
  | _ => throwError "unexpected fixture term"

private def quoteProposition (proposition : Proposition) : TermElabM Lean.Expr := do
  return mkApp4 (mkConst ``CheckedExpr.mk) (mkConst ``noPrimitives) (mkConst ``Fragment.core)
    (← quoteTerm proposition.term) (← Meta.mkEqRefl (toExpr true))

private def quotePropositions (propositions : List Proposition) : TermElabM Lean.Expr := do
  Meta.mkListLit (core ``CheckedExpr) (← propositions.mapM quoteProposition)

private def quoteScoped (e : ScopedExpr noPrimitives) : TermElabM Lean.Expr := do
  return mkApp3 (core ``ScopedExpr.mk) (← quoteTerm e.term) (toExpr e.slots)
    (← Meta.mkEqRefl (toExpr true))

private def quoteObservation (obs : Observation noPrimitives) : TermElabM Lean.Expr := do
  Meta.mkListLit (core ``ScopedExpr) (← obs.mapM quoteScoped)

private partial def quotePredicate : Predicate noPrimitives → TermElabM Lean.Expr
  | .data e => return mkApp (core ``Predicate.data) (← quoteScoped e)
  | .binary op p q => do
    return mkApp3 (core ``Predicate.binary) (toExpr op) (← quotePredicate p) (← quotePredicate q)
  | .bracket kind p obs => do
    return mkApp3 (core ``Predicate.bracket) (toExpr kind) (← quotePredicate p) (← quoteObservation obs)
  | .junction kind items => do
    return mkApp2 (core ``Predicate.junction) (toExpr kind)
      (← Meta.mkListLit (core ``Predicate) (← items.mapM quotePredicate))
  | _ => throwError "unexpected fixture predicate"

private partial def quoteForm : Form noPrimitives → TermElabM Lean.Expr
  | .state p => return mkApp (core ``Form.state) (← quotePredicate p)
  | .binary op p q => return mkApp3 (core ``Form.binary) (toExpr op) (← quoteForm p) (← quoteForm q)
  | .junction kind items => do
    return mkApp2 (core ``Form.junction) (toExpr kind)
      (← Meta.mkListLit (core ``Form) (← items.mapM quoteForm))
  | .always p => return mkApp (core ``Form.always) (← quoteForm p)
  | .alwaysBracket p obs => do
    return mkApp2 (core ``Form.alwaysBracket) (← quotePredicate p) (← quoteObservation obs)
  | _ => throwError "unexpected fixture formula"

private def orThrow {α δ : Type} [Repr δ] (what : String) : Except δ α → TermElabM α
  | .ok value => pure value
  | .error diagnostic => throwError "{what}: {reprStr diagnostic}"

/-- Certify the leaf `<1>1` of `units`, lower the statement and both steps in the
citation's environment, and quote them with the citation's view. -/
private def emit (units : String) : TermElabM Lean.Expr := do
  let source ← orThrow "parse" (parse units)
  let (plan, citation) ← orThrow "certify" (certifyLeaf library [] imports source "Safety" "1")
  let checked ← orThrow "environment" (checkCompanion library [] imports plan source)
  let registry := checked.registry
  let site := fun unit => (⟨source.name, [.unit unit]⟩ : Site)
  let statement ← orThrow "statement" (Temporal.lowerStatement registry [] noPrimitives 24 (site plan.theoremUnit))
  let initial ← orThrow "<1>1" (Temporal.lowerStatement registry [] noPrimitives 24 (site plan.initial.unit))
  let preserve ← orThrow "<1>2"
    (Temporal.lowerActionStatement registry [] noPrimitives 24 (site plan.preserve.unit))
  let .binary .implies (.junction .conjunction (.state init :: .alwaysBracket next observation :: live))
      (.always (.state invariant)) := statement.form
    | throwError "Safety does not lower to Spec => []Inv"
  let .binary .implies _ primed := preserve.predicate
    | throwError "<1>2 does not lower to an implication"
  let view := citation.view
  let viewExpr := mkApp4 (mkConst ``View.mk) (toExpr view.source) (← quotePropositions view.premises)
    (← quoteProposition view.goal) (← quotePropositions view.facts)
  Meta.mkAppM ``Fixture.mk #[toExpr plan.leaves, ← quoteForm statement.form, ← quoteForm initial.form,
    ← quotePredicate preserve.predicate, ← quotePredicate init, ← quotePredicate invariant,
    ← quotePredicate next, ← quoteObservation observation,
    ← Meta.mkListLit (core ``Form) (← live.mapM quoteForm), ← quotePredicate primed, viewExpr]

end

private noncomputable def fixture : Fixture := by_elab emit host

/-- The same tree with `Inv == x = 1 => d # 1`. The reading accepts it: it does
not compare the leaf with the imported goal. -/
private noncomputable def changed : Fixture := by_elab emit (edit host "Inv == x = 1 => d # 0" "Inv == x = 1 => d # 1")

private noncomputable def certificate :
    Certificate fixture.statement fixture.initialStep fixture.preserveStep where
  init := fixture.init
  invariant := fixture.invariant
  next := fixture.next
  observation := fixture.observation
  live := fixture.live
  primed := fixture.primed
  statement_eq := rfl
  initial_eq := rfl
  preserve_eq := rfl
  leaves := fixture.leaves
  admitted := rfl

private def d : BindingId := .declared ⟨"Host", [.unit 0, .member 0]⟩
private def j : BindingId := .declared ⟨"Host", [.unit 0, .member 1]⟩
private def x : BindingId := .declared ⟨"Host", [.unit 1, .member 0]⟩

/-- The quoted citation: `<1>1`, its source leaf, `I!Imp` through unit 4, and
the cited `Fact` at unit 2. That leaf is the certificate's first leaf. -/
private theorem fixture_source : fixture.view.source =
    ⟨"1", .initial, true, ["I"], "Imp", 4, [("Fact", 2)], .byFacts true ["I!Imp", "Fact"] ["Init", "Inv"]⟩ ∧
    certificate.leaves = [("1", .byFacts true ["I!Imp", "Fact"] ["Init", "Inv"]),
      ("2", .byFacts false [] ["Inv", "Next"])] :=
  ⟨rfl, rfl⟩

/-- A citation with the quoted view is the certificate's initial leaf. -/
private theorem binds (citation : Citation) (view : citation.view = fixture.view) :
    citation.Binds certificate .initial := by
  have source : citation.source = fixture.view.source := congrArg View.source view
  exact ⟨by rw [source, fixture_source.1], by rw [source, fixture_source.1, fixture_source.2]; simp⟩

universe u

variable {V : Type u} (I : Temporal.Interpretation V noPrimitives) (ρ : RigidEnv V) (s t : State V)

/-- The imported goal is `j = 1 => d # 0` and the only premise and cited fact
are `d # 0`, at the host constants. -/
private theorem goal_iff : fixture.view.goal.holds (proofModel I) ⟨ρ, s⟩ ↔
    Logic.implies.eval I.booleans (I.booleans.ofProp (ρ j = I.data.numeral 1))
      (I.booleans.ofProp (ρ d ≠ I.data.numeral 0)) = I.booleans.trueValue := Iff.rfl

private theorem premise_fact : ∃ fact, fixture.view.premises = [fact] ∧ fixture.view.facts = [fact] ∧
    ∀ s, (fact.holds (proofModel I) ⟨ρ, s⟩ ↔
      I.booleans.ofProp (ρ d ≠ I.data.numeral 0) = I.booleans.trueValue) :=
  ⟨_, rfl, rfl, fun _ => Iff.rfl⟩

private theorem init_iff : fixture.init.toStatePred I ρ s ↔
    I.booleans.holds (I.booleans.ofProp (s x = ρ j)) := Iff.rfl

private theorem invariant_iff : fixture.invariant.toStatePred I ρ s ↔
    I.booleans.holds (Logic.implies.eval I.booleans (I.booleans.ofProp (s x = I.data.numeral 1))
      (I.booleans.ofProp (ρ d ≠ I.data.numeral 0))) := Iff.rfl

private theorem next_iff : fixture.next.toAction I ρ s t ↔ I.booleans.holds (I.booleans.ofProp (t x = s x)) :=
  Iff.rfl

/-- Evidence for `<1>1` from the imported goal alone: `Init` is `x = j`. -/
private theorem initial_of_goal (goal : fixture.view.goal.holds (proofModel I) ⟨ρ, s⟩)
    (init : fixture.init.toStatePred I ρ s) : fixture.invariant.toStatePred I ρ s := by
  have same : s x = ρ j := (I.booleans.holds_ofProp _).mp ((init_iff I ρ s).mp init)
  rw [invariant_iff, same, (goal_iff I ρ s).mp goal]
  exact I.booleans.holds_true

/-- Evidence for `<1>2 BY DEF Inv, Next`: `Next` and stuttering keep `x`. -/
private theorem preserve_step (invariant : fixture.invariant.toStatePred I ρ s)
    (step : (fixture.next.toAction I ρ).bracket (fixture.observation.eval I ρ) s t) :
    fixture.primed.toAction I ρ s t := by
  have same : t x = s x := by
    rcases step with action | unchanged
    · exact (I.booleans.holds_ofProp _).mp ((next_iff I ρ s t).mp action)
    · have unchanged : [t x] = [s x] := unchanged
      exact (List.cons.inj unchanged).1
  show I.booleans.holds (Logic.implies.eval I.booleans (I.booleans.ofProp (t x = I.data.numeral 1))
    (I.booleans.ofProp (ρ d ≠ I.data.numeral 0)))
  rw [same]
  exact invariant

/-- `Safety` from its parsed tree, for every citation with the quoted view: the
replayed `I!Imp` and the cited `Fact` give `<1>1`, Lean evidence gives `<1>2`,
and `Certificate.sound` gives the statement. The hypothesis is the host
assumption `Fact`, `d # 0`. -/
private theorem certifiedSafety (citation : Citation) (view : citation.view = fixture.view)
    (fact : I.booleans.ofProp (ρ d ≠ I.data.numeral 0) = I.booleans.trueValue)
    (σ : Behavior (State V)) : (fixture.statement.toFormula I ρ).Sat σ := by
  have goal : citation.imported.host.goal = fixture.view.goal := congrArg View.goal view
  have facts : citation.facts = fixture.view.facts := congrArg View.facts view
  obtain ⟨premise, _, cited, holds⟩ := premise_fact I ρ
  refine citation.sound_initial certificate (binds citation view) I ρ ?_ ?_
    (preserve_step I ρ) (fun _ _ primed => primed) σ
  · intro s found member
    rw [facts, cited, List.mem_singleton] at member
    subst member
    exact (holds s).mpr fact
  · intro ρ' s holds init
    rw [goal] at holds
    exact initial_of_goal I ρ' s holds init


/-! ### The imported goal is needed, and gives no changed leaf

A model over `Nat` with `1` true and `0` false, numerals read as themselves. -/

private noncomputable def model : Temporal.Interpretation Nat noPrimitives where
  data := { numeral := id, mem := fun _ _ => False, enum := fun _ => 0, sep := fun _ _ => 0,
            image := fun _ _ => 0, choice := Data.ChoicePolicy.classical 0 }
  booleans := { trueValue := 1, falseValue := 0, holds := (· = 1), holds_true := rfl,
                not_holds_false := by decide, invalid := fun _ _ => 2 }
  external := fun _ _ admitted => nomatch admitted

/-- `<1>1` is not valid on its own: with `j = 1`, `d = 0` and `x = 1`, `Init`
holds and `Inv` fails, and so does the imported goal. Evidence in the shape
`Citation.sound_initial` requires must cover this environment, so it needs the
goal. -/
private theorem initial_needs_goal :
    ∃ (ρ : RigidEnv Nat) (s : State Nat), fixture.init.toStatePred model ρ s ∧
      ¬ fixture.invariant.toStatePred model ρ s ∧ ¬ fixture.view.goal.holds (proofModel model) ⟨ρ, s⟩ := by
  refine ⟨fun id => if id = d then 0 else 1, fun _ => 1, ?_, ?_, ?_⟩
  · rw [init_iff]
    simp [model, Booleans.ofProp, j, d]
  · rw [invariant_iff]
    simp [model, Booleans.ofProp, Logic.eval, Logic.holds, Booleans.IsBoolean, d]
  · rw [goal_iff]
    simp [model, Booleans.ofProp, Logic.eval, Logic.holds, Booleans.IsBoolean, j, d]

private theorem changed_invariant_iff : changed.invariant.toStatePred I ρ s ↔
    I.booleans.holds (Logic.implies.eval I.booleans (I.booleans.ofProp (s x = I.data.numeral 1))
      (I.booleans.ofProp (ρ d ≠ I.data.numeral 1))) := Iff.rfl

/-- The changed tree's `<1>1` does not follow from the same imported goal: with
`j = d = 1` and `x = 1`, the goal, `Fact` and `Init` hold and `x = 1 => d # 1`
fails. So no evidence of the shape `Citation.sound_initial` needs exists. -/
private theorem changed_not_established :
    changed.view.goal = fixture.view.goal ∧ changed.init = fixture.init ∧
    ¬ ∀ (ρ : RigidEnv Nat) (s : State Nat), changed.view.goal.holds (proofModel model) ⟨ρ, s⟩ →
      changed.init.toStatePred model ρ s → changed.invariant.toStatePred model ρ s := by
  refine ⟨rfl, rfl, fun established => ?_⟩
  have := established (fun _ => 1) (fun _ => 1)
    ((goal_iff model _ _).mpr (by simp [model, Booleans.ofProp, Logic.eval]))
    ((init_iff model _ _).mpr (by simp [model, Booleans.ofProp]))
  rw [changed_invariant_iff] at this
  simp [model, Booleans.ofProp, Logic.eval, Logic.holds, Booleans.IsBoolean] at this

open Lean in
run_cmd do
  let declarations := [``Citation.goal_holds, ``Citation.sound_initial, ``Citation.sound_preserve,
    ``fixture_source, ``binds, ``goal_iff, ``premise_fact, ``initial_of_goal, ``preserve_step,
    ``certifiedSafety, ``initial_needs_goal, ``changed_invariant_iff, ``changed_not_established]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- Follow this file's declarations from `certifiedSafety`. Its proof goes
  -- through the citation rule and the evidence from the imported goal, and does
  -- not apply the plain invariant rule, which takes hand evidence for every leaf.
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [``certifiedSafety]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if env.getModuleIdxFor? name |>.isNone then
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending
  for required in [``Citation.sound_initial, ``binds, ``initial_of_goal, ``preserve_step] do
    unless seen.contains required do throwError "certifiedSafety does not reach {required}"
  for forbidden in [``Certificate.sound, ``Decomposition.sound] do
    if seen.contains forbidden then throwError "certifiedSafety applies {forbidden} directly"
  logInfo m!"Axiom audit passed for {declarations.length} declarations; certifiedSafety uses Citation.sound_initial and not the plain invariant rule"

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalCitations.Examples
