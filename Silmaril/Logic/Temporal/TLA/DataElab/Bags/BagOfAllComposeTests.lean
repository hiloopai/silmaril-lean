module

import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! `BagOfAll` calls inside larger expressions, selected by `Bags.BagOfAll.compose`
from the parsed `Fixtures/BagOfAllComposeSource.tla`, with their values proved
over arbitrary fixed policies and valuations, under the strict `Composite.eval`
and under `Composite.evalSelected`, which evaluates only selected `IF` branches.
The meta checks bind every hole to the pinned declaration and body, and cover
the default lowering, origin, arity, scope and level controls. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.BagOfAllComposeSource

open Resolution Data.Tagged Bags
open Bags.BagOfAll (CheckedCall Composite Hole evalExpr)

private meta abbrev root : ModuleId := "fixture/BagOfAllComposeSource"

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def bagsText : TermElabM String := do
  let some bags := moduleUnit (include_str "Fixtures/standard/Bags.tla")
    | throwError "pinned Bags.tla has no closing line"
  return bags

private def standards : TermElabM Standards := do
  return ⟨← parse (include_str "Fixtures/standard/Naturals.tla"), ← parse (← bagsText)⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("Bags", bagsId)]

private def resolveFixture (source : Surface.Module) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM Checked := do
  ofExcept ((Bags.resolve (← standards) ((root, .parsed source links) :: sources) root).mapError reprStr)

private def fixture : TermElabM Surface.Module := parse (include_str "Fixtures/BagOfAllComposeSource.tla")

private def idOf (checked : Checked) (name : String) : TermElabM BindingId := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  return binding.id

private def composeOf (checked : Checked) (name : String) :
    TermElabM (Except BagOfAll.ComposeDiagnostic Composite) := do
  return BagOfAll.compose checked 64 (← idOf checked name)

/-- The transcription of the pinned `LOCAL Sum` (unit 8) and `BagOfAll`
(unit 12) bodies that `Graph.bagOfAll` states. -/
private def transcribed : String :=
  "---- MODULE Bags ----\nLOCAL Sum(f) ==\n" ++
    "  LET DSum[S \\in SUBSET DOMAIN f] ==\n" ++
    "         LET elt == CHOOSE e \\in S : TRUE\n" ++
    "         IN  IF S = {} THEN 0\n" ++
    "                       ELSE f[elt] + DSum[S \\ {elt}]\n" ++
    "  IN  DSum[DOMAIN f]\n" ++
    "BagOfAll(F(_), B) ==\n" ++
    "  [e \\in {F(d) : d \\in BagToSet(B)} |->\n" ++
    "     Sum( [d \\in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0] ) ]\n===="

/-- The body gate: units 8 and 12 of a parsed `Bags` module are the transcription. -/
private def bodyGate (bags : Surface.Module) : TermElabM Bool := do
  let expected ← parse transcribed
  return reprStr [bags.units[8]?, bags.units[12]?] == reprStr (expected.units.map some)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Surface.Quantifier
deriving instance ToExpr for BinderMap
deriving instance ToExpr for Bounded
deriving instance ToExpr for BinderPattern

private partial def quoteTerm (term : BagOfAll.Expr) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``signature) (mkConst ``Fragment.collections)
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .mem negated element set =>
    return node ``Term.mem #[toExpr negated, ← quoteTerm element, ← quoteTerm set]
  | .not arg => return node ``Term.not #[← quoteTerm arg]
  | .ite condition yes no =>
    return node ``Term.ite #[← quoteTerm condition, ← quoteTerm yes, ← quoteTerm no]
  | .enum args => return node ``Term.enum #[← terms args]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← terms args]
  | .graphDomain _ operand => return node ``Term.graphDomain #[enabled, ← quoteTerm operand]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .external id arity _ args =>
    let proof ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[toExpr id, toExpr arity, proof, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

/-- Reify an accepted composite. The kernel rechecks both scope proofs. -/
private def quoteComposite (composite : Composite) : TermElabM Lean.Expr := do
  let holes ← composite.holes.mapM fun hole => do
    return mkAppN (mkConst ``Bags.BagOfAll.Hole.mk) #[toExpr hole.site, ← quoteTerm hole.bag, toExpr hole.slot,
      ← quoteTerm hole.map]
  let scope ← Meta.mkEqRefl (toExpr true)
  return mkAppN (mkConst ``Bags.BagOfAll.Composite.mk) #[← Meta.mkListLit (mkConst ``Bags.BagOfAll.Hole) holes,
    ← quoteTerm composite.result, scope, scope]

private def quoteCall (call : CheckedCall) : TermElabM Lean.Expr := do
  let scope ← Meta.mkEqRefl (toExpr true)
  return mkAppN (mkConst ``Bags.BagOfAll.CheckedCall.mk) #[toExpr call.site, ← quoteTerm call.bag,
    toExpr call.keySlot, ← quoteTerm call.map, scope, scope]

private def unitOf (checked : Checked) (name : String) : TermElabM Nat := do
  let .declared ⟨_, [.unit unit]⟩ ← idOf checked name | throwError "{name} is not a top-level definition"
  return unit

/-- Every hole is a call of the pinned declaration at its call site. -/
private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← fixture)
  match ← composeOf checked name with
  | .ok composite =>
    for hole in composite.holes do
      let some reference := (checked.registry.moduleAt hole.site.moduleId).bind (·.referenceAt hole.site.path)
        | throwError "{name}: no reference at a hole site"
      unless reference.target == BagOfAll.standardId do throwError "{name}: a hole is not a pinned call"
    quoteComposite composite
  | .error error => throwError "{name}: {reprStr error}"

private def emitCall (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← fixture)
  match BagOfAll.check checked (← unitOf checked name) 64 with
  | .ok call => quoteCall call
  | .error error => throwError "{name}: {reprStr error}"

private def decoyId : ModuleId := "fixture/decoy/Bags"

-- Pinned identity and body, the unchanged default lowering, and origin,
-- arity, scope and level controls.
run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let checked ← resolveFixture (← fixture)
  let some bags := checked.registry.moduleAt bagsId | throwError "missing pinned Bags"
  let some ofAll := bags.exports.find? (·.id == BagOfAll.standardId) | throwError "missing BagOfAll"
  unless ofAll.name == .ident "BagOfAll" && ofAll.kind == .operator &&
      ofAll.slots == [.operator 1, .expression] do
    throwError "unexpected BagOfAll declaration"
  -- A changed body fails the gate under the same ID.
  unless ← bodyGate pinned.bags do
    throwError "pinned Sum and BagOfAll bodies differ from the transcribed contract"
  let changed := (← bagsText).replace "THEN B[d] ELSE 0" "THEN B[d] ELSE 1"
  if changed == (← bagsText) then throwError "the body mutation did not apply"
  if ← bodyGate (← parse changed) then throwError "a changed BagOfAll body passed the gate"
  -- The default lowering is unchanged: a BagOfAll expression still fails at LOCAL Sum.
  for name in ["CopiesFalse", "Card", "Nest", "Merge"] do
    let .error (.lowering ⟨_, .unsupported .letDeclaration⟩) := checked.lowerState 64 (← idOf checked name)
      | throwError "{name}: LOCAL Sum acquired a denotation"
  -- And the root-only path still rejects a call inside a larger expression.
  let .error (.wrongOrigin _ _) := BagOfAll.check checked (← unitOf checked "CopiesFalse") 64
    | throwError "check accepted a nested call"
  -- Without a call, compose is the ordinary state lowering.
  let .ok plain ← composeOf checked "B" | throwError "B was rejected"
  let .ok lowered := checked.lowerState 64 (← idOf checked "B") | throwError "B does not lower"
  unless plain.holes.isEmpty && reprStr plain.result == reprStr lowered.term do
    throwError "compose differs from lowerState without a call"
  -- One call substituted at two occurrences of `CopiesIn`'s formal is one hole.
  let .ok copies ← composeOf checked "CopiesFalse" | throwError "CopiesFalse was rejected"
  unless copies.holes.length == 1 do throwError "CopiesFalse has {copies.holes.length} holes"
  -- `\sqsubseteq` expands from its body, reading the hole on either side.
  for name in ["Sub", "NotSub"] do
    let .ok sub ← composeOf checked name | throwError "{name} was rejected"
    let [hole] := sub.holes | throwError "{name} has {sub.holes.length} holes"
    let needle := reprStr (Term.witness (signature := signature) (fragment := .collections) hole.slot)
    unless ((reprStr sub.result).splitOn needle).length > 1 do throwError "{name} ignores its hole"
  -- A closed call under a quantifier is a hole; one that reads the bound
  -- variable, in its operand or through an enclosing actual, has no single value.
  let .ok bound ← composeOf checked "Bound" | throwError "Bound was rejected"
  unless bound.holes.length == 1 do throwError "Bound has {bound.holes.length} holes"
  let .error (.boundOperand site) ← composeOf checked "BoundOperand" | throwError "BoundOperand was accepted"
  unless site.path.getLast? == some (.argument 0) do throwError "unexpected BoundOperand site"
  let .error (.boundOperand _) ← composeOf checked "NestedCapture" | throwError "NestedCapture was accepted"
  -- A primed actual makes the definition action level.
  let .error (.endpoint (.wrongLevel _ .state .action)) ← composeOf checked "Primed"
    | throwError "Primed was accepted"
  -- No root reference reaches LOCAL Sum. The fixture's `Sum` is its own declaration.
  if (checked.registry.moduleAt root).any (fun m => m.references.any (·.2.target == .declared ⟨bagsId, [.unit 8]⟩)) then
    throwError "the root reached LOCAL Sum"
  -- A module named Bags under another identity keeps its own BagOfAll body.
  let decoy ← parse "---- MODULE Bags ----\nBagOfAll(F(_), B) == <<F(B)>>\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Bags\n" ++
    "Out == <<BagOfAll(LAMBDA n : n, 15)>>\n====")
  let decoyChecked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Bags", decoyId)]
  let .ok other ← composeOf decoyChecked "Out" | throwError "the decoy did not lower"
  let .tuple _ [.tuple _ [.numeral 15]] := other.result | throwError "unexpected decoy result"
  unless other.holes.isEmpty do throwError "a decoy BagOfAll became a hole"
  -- So does a root declaration named BagOfAll.
  let own ← parse ("---- MODULE Own ----\nEXTENDS Naturals\nBagOfAll(F(_), B) == <<F(B)>>\n" ++
    "Out == <<BagOfAll(LAMBDA n : n, 15)>>\n====")
  let .ok mine ← composeOf (← resolveFixture own [] [("Naturals", Sequences.naturalsId)]) "Out"
    | throwError "the root BagOfAll did not lower"
  let .tuple _ [.tuple _ [.numeral 15]] := mine.result | throwError "unexpected root result"
  unless mine.holes.isEmpty do throwError "a root BagOfAll became a hole"
  -- A binary actual does not fit the unary operator slot, directly or through
  -- an operator parameter.
  for out in ["BagOfAll(Pair, B)", "Count(Pair, B)", "BagOfAll(LAMBDA a, b : a, B)"] do
    let binary ← parse ("---- MODULE Binary ----\nEXTENDS Naturals, Bags\nB == [n \\in {1} |-> 1]\n" ++
      "Pair(a, b) == <<a, b>>\nCount(G(_), S) == BagCardinality(BagOfAll(G, S))\nOut == " ++ out ++ "\n====")
    if let .ok _ := Bags.resolve pinned [(root, .parsed binary imports)] root then
      throwError "{out} resolved"
  logInfo "Pinned BagOfAll identity and body, default lowering, origin, arity, scope and level controls passed"

end

private def merge : Composite := by_elab emit "Merge"
private def mergeCall : CheckedCall := by_elab emitCall "Merge"
private def copiesFalse : Composite := by_elab emit "CopiesFalse"
private def copiesTrue : Composite := by_elab emit "CopiesTrue"
private def card : Composite := by_elab emit "Card"
private def nest : Composite := by_elab emit "Nest"
private def nestMap : Composite := by_elab emit "NestMap"
private def capture : Composite := by_elab emit "Capture"
private def letBound : Composite := by_elab emit "LetBound"
private def through : Composite := by_elab emit "Through"
private def throughNamed : Composite := by_elab emit "ThroughNamed"
private def ifDefined : Composite := by_elab emit "IfDefined"
private def ifStrict : Composite := by_elab emit "IfStrict"
private def stateCopies : Composite := by_elab emit "StateCopies"
private def nonFunction : Composite := by_elab emit "NonFunction"
private def zeroMember : Composite := by_elab emit "ZeroMember"
private def infiniteBag : Composite := by_elab emit "InfiniteBag"
private def ifSelected : Composite := by_elab emit "IfSelected"
private def ifNested : Composite := by_elab emit "IfNested"
private def ifUndefined : Composite := by_elab emit "IfUndefined"
private def ifConditionUndefined : Composite := by_elab emit "IfConditionUndefined"
private def ifNonBoolean : Composite := by_elab emit "IfNonBoolean"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

private noncomputable abbrev ev (term : BagOfAll.Expr) (w : Nat → Value.{u}) : Value.{u} :=
  evalExpr policy collection invalid valuation term w

private abbrev empty : Nat → Value.{u} := fun _ => .set .empty

private theorem ev_function {site : Site} {binder : BindingId} {slot : Nat} {bound body : BagOfAll.Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation (.function rfl site binder slot bound body) w =
      .function (Graph.ofFn s fun x => ev policy collection invalid valuation body (withWitness w slot x)) := by
  change (policy.collectionOperations collection).function (ev policy collection invalid valuation bound w)
    (fun x => ev policy collection invalid valuation body (withWitness w slot x)) = _
  rw [hb]
  simp [Tagged.Policy.collectionOperations]

private theorem ev_domain {operand : BagOfAll.Expr} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ev policy collection invalid valuation operand w = .function g) :
    ev policy collection invalid valuation (.graphDomain rfl operand) w = .set g.domain := by
  change Value.domain policy.numeric (ev policy collection invalid valuation operand w) = _
  rw [hg, Value.domain_function]

private def copiesTerm (key bag : BagOfAll.Expr) : BagOfAll.Expr :=
  .ite (.mem false key (.graphDomain rfl bag)) (.index rfl bag key) (.numeral 0)

/-- `CopiesIn(e, B) == IF BagIn(e, B) THEN B[e] ELSE 0`, after expanding
`BagIn` and `BagToSet`. -/
private theorem ev_copies {bag key : BagOfAll.Expr} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ev policy collection invalid valuation bag w = .function g) :
    ev policy collection invalid valuation (copiesTerm key bag) w =
      g.copies (ev policy collection invalid valuation key w) := by
  classical
  generalize hk : ev policy collection invalid valuation key w = k
  have domain := ev_domain policy collection invalid valuation hg
  change (let value := policy.booleans.ofProp (Value.mem (ev policy collection invalid valuation key w)
      (ev policy collection invalid valuation (.graphDomain rfl bag) w))
    if policy.booleans.IsBoolean value then
      if policy.booleans.holds value then
        Value.apply policy.numeric (ev policy collection invalid valuation bag w)
          (ev policy collection invalid valuation key w)
      else Value.integer (Int.ofNat 0)
    else policy.booleans.invalid .conditional [value, _, _]) = _
  rw [domain, hg, hk]
  by_cases hm : g.domain.mem k
  · obtain ⟨y, hy⟩ := Graph.mem_domain.mp hm
    simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, hm,
      Value.apply_function _ hy, Graph.copies_of_relates hy]
  · simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, hm, Graph.copies_of_not_mem hm,
      Value.isTrue, Value.boolean_injective.eq_iff]

private theorem cardinalityAdmitted : signature bagCardinalityId = some 1 := rfl

private theorem ev_cardinality {bag : BagOfAll.Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.external bagCardinalityId 1 cardinalityAdmitted [bag]) w =
      Value.bagCardinality invalid (ev policy collection invalid valuation bag w) := rfl

private noncomputable abbrev one : Value.{u} := .integer 1
private noncomputable abbrev two : Value.{u} := .integer 2
private noncomputable abbrev three : Value.{u} := .integer 3

/-- `B == [n \in {1, 2, 3} |-> n]`: one copy of `1`, two of `2` and three of `3`. -/
private noncomputable abbrev bGraph : Graph.{u} := Graph.ofFn (SetData.enum [one, two, three]) fun x => x

private theorem integer_ne {a b : Int} (h : a ≠ b) : Value.integer.{u} a ≠ Value.integer b :=
  fun e => h (Value.integer_injective e)

private theorem keys_nodup : [one.{u}, two, three].Nodup := by
  simp [integer_ne]

private theorem ev_b {site : Site} {binder : BindingId} {slot : Nat} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.function rfl site binder slot
      (.enum [.numeral 1, .numeral 2, .numeral 3]) (.witness slot)) w = .function bGraph := by
  rw [ev_function policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl]
  congr 2
  funext x
  show withWitness w slot x slot = x
  simp [withWitness]

private theorem bGraph_count {x : Value.{u}} (hx : x ∈ [one.{u}, two, three]) :
    bGraph.count x = (x.asInt.getD 0).toNat := by
  simp [Graph.count, Graph.copies, Graph.lookup_ofFn (show (SetData.enum [one.{u}, two, three]).mem x by simpa using hx)]

@[simp] private theorem count_one : bGraph.{u}.count one = 1 := by
  rw [bGraph_count (by simp)]
  simp [Value.asInt_integer]
@[simp] private theorem count_two : bGraph.{u}.count two = 2 := by
  rw [bGraph_count (by simp)]
  simp [Value.asInt_integer]
@[simp] private theorem count_three : bGraph.{u}.count three = 3 := by
  rw [bGraph_count (by simp)]
  simp [Value.asInt_integer]

private theorem bGraph_bag : bGraph.{u}.IsBag := by
  intro x y hr
  obtain ⟨hx, rfl⟩ := Graph.relates_ofFn.mp hr
  simp only [SetData.mem_enum, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  exacts [⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩]

private theorem bGraph_finite : bGraph.{u}.domain.Finite := by
  simpa using SetData.finite_enum [one.{u}, two, three]

private theorem bGraph_cardinality : bGraph.{u}.bagCardinality = some 6 := by
  rw [Graph.bagCardinality_of_bag bGraph_bag bGraph_finite, Graph.domain_ofFn,
    Graph.partialCount_enum _ keys_nodup]
  simp

private theorem count_pushforward (F : Value.{u} → Value.{u}) (e : Value.{u}) :
    (bGraph.bagOfAll F).count e =
      (open Classical in (([one, two, three].filter fun d => F d = e).map bGraph.count).sum) :=
  Graph.count_bagOfAll_enum keys_nodup (Graph.domain_ofFn _ _) F e

private theorem result_bag (F : Value.{u} → Value.{u}) : (bGraph.bagOfAll F).IsBag :=
  bGraph_bag.bagOfAll_of_finite bGraph_finite

private theorem result_finite (F : Value.{u} → Value.{u}) : (bGraph.bagOfAll F).domain.Finite := by
  rw [Graph.domain_bagOfAll]
  refine (bGraph_finite.image F).subset fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := SetData.mem_image.mp hx
  exact ⟨y, hy, rfl⟩

private theorem result_cardinality (F : Value.{u} → Value.{u}) :
    (bGraph.bagOfAll F).bagCardinality = some 6 := by
  rw [bGraph_bag.bagCardinality_bagOfAll bGraph_finite, bGraph_cardinality]

private theorem result_copies (F : Value.{u} → Value.{u}) (e : Value.{u}) :
    (bGraph.bagOfAll F).copies e = .integer ((bGraph.bagOfAll F).count e) :=
  (result_bag F).copies e

private def holeAt (composite : Composite) (i : Nat) : Hole :=
  composite.holes.getD i ⟨⟨"", []⟩, .numeral 0, 0, .numeral 0⟩

/-- The actual of a hole applied at its slot, over earlier hole values `w`. -/
private noncomputable abbrev mapOf (hole : Hole) (w : Nat → Value.{u} := empty) : Value.{u} → Value.{u} :=
  fun key => ev policy collection invalid valuation hole.map (withWitness w hole.slot key)

private theorem ev_slot {slot : Nat} {v : Value.{u}} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.witness slot) (withWitness w slot v) = v := by
  simp [ev, evalExpr, Term.eval, withWitness]

/-- A hole over `B` is the pushed-forward `B`. -/
private theorem value_b {hole : Hole} {w : Nat → Value.{u}}
    (bag : ev policy collection invalid valuation hole.bag w = .function bGraph) :
    hole.value policy collection invalid valuation w =
      some (.function (bGraph.bagOfAll (mapOf policy collection invalid valuation hole w))) :=
  Hole.value_of_bag policy collection invalid valuation bag bGraph_bag bGraph_finite

/-- A composite with one hole over `B` reads the pushed-forward `B` in the hole's slot. -/
private theorem eval_one (composite : Composite) (holes : composite.holes = [holeAt composite 0])
    (bag : ev policy collection invalid valuation (holeAt composite 0).bag empty = .function bGraph) :
    composite.eval policy collection invalid valuation =
      some (ev policy collection invalid valuation composite.result (withWitness empty (holeAt composite 0).slot
        (.function (bGraph.bagOfAll (mapOf policy collection invalid valuation (holeAt composite 0)))))) := by
  apply composite.eval_of_evalHoles
  rw [holes, BagOfAll.evalHoles_cons_of_value policy collection invalid valuation
    (value_b policy collection invalid valuation bag)]
  rfl

/-! ### The parsed fixture -/

/-- At the root, a composite is the checked call of `Bags.BagOfAll.check`. -/
private theorem root_agrees :
    merge.eval policy collection invalid valuation = mergeCall.eval policy collection invalid valuation := by
  have call : (holeAt merge 0).value policy collection invalid valuation empty =
      mergeCall.eval policy collection invalid valuation := rfl
  rw [Composite.eval, show merge.holes = [holeAt merge 0] from rfl, ← call]
  cases h : (holeAt merge 0).value policy collection invalid valuation empty with
  | none => rw [BagOfAll.evalHoles_cons_of_none policy collection invalid valuation h, Option.map_none]
  | some v =>
    rw [BagOfAll.evalHoles_cons_of_value policy collection invalid valuation h]
    exact congrArg some (ev_slot policy collection invalid valuation)

private theorem merge_map (composite : Composite)
    (h : (holeAt composite 0).map = .eq false (.witness (holeAt composite 0).slot) (.numeral 1)) :
    mapOf policy collection invalid valuation (holeAt composite 0) = fun k => policy.booleans.ofProp (k = one) := by
  funext k
  rw [mapOf, h]
  change policy.booleans.ofProp (withWitness empty (holeAt composite 0).slot k (holeAt composite 0).slot =
    Value.integer (Int.ofNat 1)) = _
  simp [withWitness]

private theorem merge_counts (b : Bool) :
    (bGraph.bagOfAll fun k => policy.booleans.ofProp (k = one)).count (.boolean b) = if b then 1 else 5 := by
  rw [count_pushforward]
  cases b <;>
  simp [Booleans.ofProp, Tagged.Policy.booleans, integer_ne, Value.boolean_injective.eq_iff]

/-- `CopiesIn(k, B)` where the bag is a slot holding a function. -/
private theorem ev_copies_at {key : BagOfAll.Expr} {slot : Nat} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hw : w slot = .function g) :
    ev policy collection invalid valuation (copiesTerm key (.witness slot)) w =
      g.copies (ev policy collection invalid valuation key w) :=
  ev_copies policy collection invalid valuation hw

/-- `CopiesIn(FALSE, BagOfAll(LAMBDA n : n = 1, B)) = 5`: the two copies of `2`
and three of `3` merge. `CopiesIn(TRUE, Merge) = 1` through a definition. -/
private theorem parsed_copies :
    copiesFalse.eval policy collection invalid valuation = some (.integer 5) ∧
    copiesTrue.eval policy collection invalid valuation = some (.integer 1) := by
  constructor
  · rw [eval_one policy collection invalid valuation copiesFalse rfl (ev_b policy collection invalid valuation),
      show copiesFalse.result = copiesTerm (.boolean false) (.witness 1) from rfl]
    refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
    change (bGraph.bagOfAll _).copies (.boolean false) = _
    rw [result_copies, merge_map policy collection invalid valuation _ rfl, merge_counts]
    rfl
  · rw [eval_one policy collection invalid valuation copiesTrue rfl (ev_b policy collection invalid valuation),
      show copiesTrue.result = copiesTerm (.boolean true) (.witness 1) from rfl]
    refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
    change (bGraph.bagOfAll _).copies (.boolean true) = _
    rw [result_copies, merge_map policy collection invalid valuation _ rfl, merge_counts]
    rfl

/-- `BagCardinality` of a pushforward is that of `B`, for the merging map, the
injective `n + 10` passed through an operator parameter, and the named `Tag`. -/
private theorem parsed_cardinality :
    card.eval policy collection invalid valuation = some (.integer 6) ∧
    through.eval policy collection invalid valuation = some (.integer 6) ∧
    throughNamed.eval policy collection invalid valuation = some (.integer 6) := by
  have total (composite : Composite) (holes : composite.holes = [holeAt composite 0])
      (bag : ev policy collection invalid valuation (holeAt composite 0).bag empty = .function bGraph)
      (result : composite.result = .external bagCardinalityId 1 cardinalityAdmitted
        [.witness (holeAt composite 0).slot]) :
      composite.eval policy collection invalid valuation = some (.integer 6) := by
    rw [eval_one policy collection invalid valuation composite holes bag, result]
    exact congrArg some ((congrArg (Value.bagCardinality invalid) (ev_slot policy collection invalid valuation)).trans
      (Value.bagCardinality_function invalid (result_cardinality _)))
  exact ⟨total card rfl (ev_b policy collection invalid valuation) rfl,
    total through rfl (ev_b policy collection invalid valuation) rfl,
    total throughNamed rfl (ev_b policy collection invalid valuation) rfl⟩

open Classical in
/-- `CopiesIn(TRUE, BagOfAll(LAMBDA t : ~t, BagOfAll(LAMBDA n : n = 1, B))) = 5`:
the inner call's result is the outer call's operand. -/
private theorem parsed_nest : nest.eval policy collection invalid valuation = some (.integer 5) := by
  let F := mapOf policy collection invalid valuation (holeAt nest 0)
  let W := withWitness empty (holeAt nest 0).slot (.function (bGraph.bagOfAll F))
  have inner := value_b policy collection invalid valuation (hole := holeAt nest 0) (w := empty)
    (ev_b policy collection invalid valuation)
  have outer := Hole.value_of_bag policy collection invalid valuation (hole := holeAt nest 1) (witnesses := W)
    (ev_slot policy collection invalid valuation) (result_bag F) (result_finite F)
  rw [Composite.eval, show nest.holes = [holeAt nest 0, holeAt nest 1] from rfl,
    BagOfAll.evalHoles_cons_of_value policy collection invalid valuation inner,
    BagOfAll.evalHoles_cons_of_value policy collection invalid valuation outer,
    show nest.result = copiesTerm (.boolean true) (.witness 2) from rfl]
  refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
  have negate : (fun key => evalExpr policy collection invalid valuation (holeAt nest 1).map
      (withWitness W (holeAt nest 1).slot key)) ∘ F = fun d => policy.booleans.ofProp (¬ d = one) := by
    funext d
    rw [Function.comp, show F = _ from merge_map policy collection invalid valuation nest rfl]
    change (if policy.booleans.IsBoolean (policy.booleans.ofProp (d = one)) then
      policy.booleans.ofProp (¬ policy.booleans.holds (policy.booleans.ofProp (d = one)))
      else policy.booleans.invalid .negation [policy.booleans.ofProp (d = one)]) = _
    simp only [policy.booleans.isBoolean_ofProp, policy.booleans.holds_ofProp, ite_true]
  change ((bGraph.bagOfAll F).bagOfAll _).copies (.boolean true) = _
  rw [bGraph_bag.bagOfAll_comp bGraph_finite, negate, result_copies, count_pushforward]
  simp [Booleans.ofProp, Tagged.Policy.booleans, integer_ne, Value.boolean_injective.eq_iff]

/-- `CopiesIn(3, BagOfAll(LAMBDA n : CopiesIn(n, BagOfAll(LAMBDA m : m, B)), B)) = 3`:
a closed call inside an actual is an earlier hole. -/
private theorem parsed_nestMap : nestMap.eval policy collection invalid valuation = some (.integer 3) := by
  have inner := value_b policy collection invalid valuation (hole := holeAt nestMap 0) (w := empty)
    (ev_b policy collection invalid valuation)
  have id : mapOf policy collection invalid valuation (holeAt nestMap 0) = _root_.id := by
    funext k
    exact ev_slot policy collection invalid valuation
  rw [id, bGraph_bag.bagOfAll_id] at inner
  let w := withWitness empty (holeAt nestMap 0).slot (.function bGraph)
  have outer := value_b policy collection invalid valuation (hole := holeAt nestMap 1) (w := w)
    (ev_b policy collection invalid valuation)
  have copies : mapOf policy collection invalid valuation (holeAt nestMap 1) w = bGraph.copies := by
    funext k
    exact (ev_copies_at policy collection invalid valuation (key := .witness 1) rfl).trans
      (congrArg bGraph.copies (ev_slot policy collection invalid valuation))
  rw [Composite.eval, show nestMap.holes = [holeAt nestMap 0, holeAt nestMap 1] from rfl,
    BagOfAll.evalHoles_cons_of_value policy collection invalid valuation inner,
    BagOfAll.evalHoles_cons_of_value policy collection invalid valuation outer,
    show nestMap.result = copiesTerm (.numeral 3) (.witness 1) from rfl]
  refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
  change (bGraph.bagOfAll _).copies (.integer 3) = _
  rw [result_copies, copies, count_pushforward]
  simp [bGraph_bag.copies, integer_ne]

/-- The actual's `d` and `e` are the caller's `d == 0` and `e == 7`, and a
`LET` definition around the call is visible to the actual. -/
private theorem parsed_capture :
    capture.eval policy collection invalid valuation = some (.integer 3) ∧
    letBound.eval policy collection invalid valuation = some (.integer 2) := by
  constructor
  · rw [eval_one policy collection invalid valuation capture rfl (ev_b policy collection invalid valuation),
      show capture.result = copiesTerm (.tuple rfl [.numeral 3, .numeral 0, .numeral 7]) (.witness 1) from rfl]
    refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
    have map : mapOf policy collection invalid valuation (holeAt capture 0) =
        fun k => .tuple [k, .integer 0, .integer 7] := by
      funext k
      rfl
    change (bGraph.bagOfAll _).copies (.tuple [three, .integer 0, .integer 7]) = _
    rw [result_copies, map, count_pushforward]
    simp [integer_ne, Value.tuple_injective.eq_iff]
  · rw [eval_one policy collection invalid valuation letBound rfl (ev_b policy collection invalid valuation),
      show letBound.result = copiesTerm (.tuple rfl [.numeral 2, .numeral 5]) (.witness 1) from rfl]
    refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
    have map : mapOf policy collection invalid valuation (holeAt letBound 0) = fun k => .tuple [k, .integer 5] := by
      funext k
      rfl
    change (bGraph.bagOfAll _).copies (.tuple [two, .integer 5]) = _
    rw [result_copies, map, count_pushforward]
    simp [integer_ne, Value.tuple_injective.eq_iff]

open Classical in
/-- `IF BagCardinality(BagOfAll(LAMBDA n : n, B)) = 6 THEN 1 ELSE 0` is `1`. -/
private theorem parsed_ifDefined : ifDefined.eval policy collection invalid valuation = some (.integer 1) := by
  rw [eval_one policy collection invalid valuation ifDefined rfl (ev_b policy collection invalid valuation)]
  refine congrArg some ?_
  have six : Value.bagCardinality invalid (.function (bGraph.bagOfAll (mapOf policy collection invalid valuation
      (holeAt ifDefined 0)))) = .integer (Int.ofNat 6) :=
    Value.bagCardinality_function invalid (result_cardinality _)
  change (let value := policy.booleans.ofProp (Value.bagCardinality invalid
      (.function (bGraph.bagOfAll (mapOf policy collection invalid valuation (holeAt ifDefined 0)))) =
        .integer (Int.ofNat 6))
    if policy.booleans.IsBoolean value then
      if policy.booleans.holds value then Value.integer (Int.ofNat 1) else Value.integer (Int.ofNat 0)
    else policy.booleans.invalid .conditional [value, _, _]) = _
  rw [six]
  simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, Value.isTrue]

open Classical in
/-- With `VARIABLE x`, `CopiesIn(x, BagOfAll(LAMBDA n : x, B)) = 6` at every valuation. -/
private theorem parsed_stateCopies : stateCopies.eval policy collection invalid valuation = some (.integer 6) := by
  let x := valuation.flexible (.declared ⟨"fixture/BagOfAllComposeSource", [.unit 0, .member 0]⟩)
  rw [eval_one policy collection invalid valuation stateCopies rfl (ev_b policy collection invalid valuation),
    show stateCopies.result = copiesTerm (.flexible (.declared ⟨"fixture/BagOfAllComposeSource",
      [.unit 0, .member 0]⟩)) (.witness 1) from rfl]
  refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
  have map : mapOf policy collection invalid valuation (holeAt stateCopies 0) = fun _ => x := by
    funext k
    rfl
  change (bGraph.bagOfAll _).copies x = _
  rw [result_copies, map, count_pushforward]
  simp

/-- Guarded failure: a non-function, a zero multiplicity and an infinite domain
give no value, wherever the call occurs. Under `eval` the guard is strict: a
call in a branch that is not taken still has to be defined. -/
private theorem parsed_outside :
    nonFunction.eval policy collection invalid valuation = none ∧
    zeroMember.eval policy collection invalid valuation = none ∧
    infiniteBag.eval policy collection invalid valuation = none ∧
    ifStrict.eval policy collection invalid valuation = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Composite.eval_of_evalHoles_none policy collection invalid valuation ?_
    rw [show nonFunction.holes = [holeAt nonFunction 0] from rfl]
    exact BagOfAll.evalHoles_cons_of_none policy collection invalid valuation
      (Hole.value_of_nonfunction policy collection invalid valuation rfl (Value.asFunction_boolean true))
  · refine Composite.eval_of_evalHoles_none policy collection invalid valuation ?_
    rw [show zeroMember.holes = [holeAt zeroMember 0] from rfl]
    refine BagOfAll.evalHoles_cons_of_none policy collection invalid valuation
      (Hole.value_of_not_bag policy collection invalid valuation
        (ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl) fun h => ?_)
    obtain ⟨n, pos, eq⟩ := h.1 one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : (0 : Int) = n := Value.integer_injective eq
    omega
  · refine Composite.eval_of_evalHoles_none policy collection invalid valuation ?_
    rw [show infiniteBag.holes = [holeAt infiniteBag 0] from rfl]
    refine BagOfAll.evalHoles_cons_of_none policy collection invalid valuation
      (Hole.value_of_not_bag policy collection invalid valuation
        (ev_function policy collection invalid valuation (s := SetData.naturals) rfl) fun h => ?_)
    exact SetData.not_finite_naturals (by simpa using h.2)
  · refine Composite.eval_of_evalHoles_none policy collection invalid valuation ?_
    rw [show ifStrict.holes = [holeAt ifStrict 0] from rfl]
    exact BagOfAll.evalHoles_cons_of_none policy collection invalid valuation
      (Hole.value_of_nonfunction policy collection invalid valuation rfl (Value.asFunction_boolean true))

/-! ### Selected-branch evaluation -/

/-- A term other than `.ite` that reads only assigned slots. -/
private theorem sel_leaf {w : Nat → Value.{u}} {assigned : List Nat} {term : BagOfAll.Expr}
    (shape : ∀ c y n, term ≠ .ite c y n) (h : term.isWellFormed assigned = true) :
    BagOfAll.selectBranch policy collection invalid valuation w assigned term = some (ev policy collection invalid valuation term w) :=
  BagOfAll.selectBranch_of_wellFormed policy collection invalid valuation shape h

private theorem sel_constant {w : Nat → Value.{u}} {assigned : List Nat} {b : Bool} {y n : BagOfAll.Expr} :
    BagOfAll.selectBranch policy collection invalid valuation w assigned (.ite (.boolean b) y n) =
      if b then BagOfAll.selectBranch policy collection invalid valuation w assigned y
      else BagOfAll.selectBranch policy collection invalid valuation w assigned n := by
  have leaf := sel_leaf policy collection invalid valuation (w := w) (assigned := assigned)
    (term := .boolean b) (fun _ _ _ => nofun) rfl
  cases b
  · rw [BagOfAll.selectBranch_ite_ofProp policy collection invalid valuation (p := False)
      (leaf.trans (congrArg some (Booleans.ofProp_false _).symm))]
    simp
  · rw [BagOfAll.selectBranch_ite_ofProp policy collection invalid valuation (p := True)
      (leaf.trans (congrArg some (Booleans.ofProp_true _).symm))]
    simp

/-- `IF FALSE THEN BagCardinality(BagOfAll(LAMBDA n : n, TRUE)) ELSE 0` is `0`,
and the nested `IF FALSE THEN ... ELSE IF TRUE THEN 2 ELSE CopiesIn(1, BagOfAll(LAMBDA n : n, 0))`
is `2`: only the selected branches have to be defined. -/
private theorem selected_constant :
    ifStrict.evalSelected policy collection invalid valuation = some (.integer 0) ∧
    ifNested.evalSelected policy collection invalid valuation = some (.integer 2) := by
  constructor
  · change BagOfAll.selectBranch policy collection invalid valuation _ _ (.ite (.boolean false) _ (.numeral 0)) = _
    rw [sel_constant]
    exact sel_leaf policy collection invalid valuation (fun _ _ _ => nofun) rfl
  · change BagOfAll.selectBranch policy collection invalid valuation _ _
      (.ite (.boolean false) _ (.ite (.boolean true) (.numeral 2) _)) = _
    rw [sel_constant, sel_constant]
    exact sel_leaf policy collection invalid valuation (fun _ _ _ => nofun) rfl

/-- `IF BagCardinality(BagOfAll(LAMBDA n : n, B)) = 6 THEN CopiesIn(3, BagOfAll(LAMBDA n : n, B))
ELSE BagCardinality(BagOfAll(LAMBDA n : n, TRUE))` is `3`: the condition's
hole and the selected branch's hole are defined, the third is not. Strict
evaluation gives no value. -/
private theorem selected_branch :
    ifSelected.evalSelected policy collection invalid valuation = some (.integer 3) ∧
    ifSelected.eval policy collection invalid valuation = none := by
  have id0 : mapOf policy collection invalid valuation (holeAt ifSelected 0) = _root_.id := by
    funext k
    exact ev_slot policy collection invalid valuation
  have first := value_b policy collection invalid valuation (hole := holeAt ifSelected 0) (w := empty)
    (ev_b policy collection invalid valuation)
  rw [id0, bGraph_bag.bagOfAll_id] at first
  let w0 := withWitness empty (holeAt ifSelected 0).slot (.function bGraph)
  have second := value_b policy collection invalid valuation (hole := holeAt ifSelected 1) (w := w0)
    (ev_b policy collection invalid valuation)
  have id1 : mapOf policy collection invalid valuation (holeAt ifSelected 1) w0 = _root_.id := by
    funext k
    exact ev_slot policy collection invalid valuation
  rw [id1, bGraph_bag.bagOfAll_id] at second
  let w1 := withWitness w0 (holeAt ifSelected 1).slot (.function bGraph)
  have third : (holeAt ifSelected 2).value policy collection invalid valuation w1 = none :=
    Hole.value_of_nonfunction policy collection invalid valuation rfl (Value.asFunction_boolean true)
  have holes : ifSelected.holes = [holeAt ifSelected 0, holeAt ifSelected 1, holeAt ifSelected 2] := rfl
  constructor
  · have assigned : BagOfAll.assignHoles policy collection invalid valuation empty [] ifSelected.holes =
        (w1, [(holeAt ifSelected 1).slot, (holeAt ifSelected 0).slot]) := by
      rw [holes, BagOfAll.assignHoles_cons_of_value policy collection invalid valuation rfl rfl first,
        BagOfAll.assignHoles_cons_of_value policy collection invalid valuation rfl rfl second,
        BagOfAll.assignHoles_cons_of_none policy collection invalid valuation third]
      rfl
    rw [Composite.evalSelected_of_assignHoles policy collection invalid valuation assigned]
    change BagOfAll.selectBranch policy collection invalid valuation w1 _
      (.ite (.eq false (.external bagCardinalityId 1 cardinalityAdmitted [.witness 1]) (.numeral 6))
        (copiesTerm (.numeral 3) (.witness 3)) _) = _
    have six : Value.bagCardinality invalid (.function bGraph) = .integer (Int.ofNat 6) :=
      Value.bagCardinality_function invalid bGraph_cardinality
    have condition := sel_leaf policy collection invalid valuation (w := w1)
      (assigned := [(holeAt ifSelected 1).slot, (holeAt ifSelected 0).slot])
      (term := .eq false (.external bagCardinalityId 1 cardinalityAdmitted [.witness 1]) (.numeral 6))
      (fun _ _ _ => nofun) rfl
    have holds : ev policy collection invalid valuation
        (.eq false (.external bagCardinalityId 1 cardinalityAdmitted [.witness 1]) (.numeral 6)) w1 =
        policy.booleans.ofProp True := by
      change policy.booleans.ofProp (Value.bagCardinality invalid (.function bGraph) = .integer (Int.ofNat 6)) = _
      rw [six]
      simp
    rw [BagOfAll.selectBranch_ite_ofProp policy collection invalid valuation (condition.trans (congrArg some holds)),
      ite_eq_left trivial, copiesTerm]
    have leaf := fun (term : BagOfAll.Expr) (shape : ∀ c y n, term ≠ .ite c y n)
      (h : term.isWellFormed [(holeAt ifSelected 1).slot, (holeAt ifSelected 0).slot] = true) =>
      sel_leaf policy collection invalid valuation (w := w1) shape h
    rw [BagOfAll.selectBranch_ite_eval policy collection invalid valuation
      ((leaf (.mem false (.numeral 3) (.graphDomain rfl (.witness 3)))  (fun _ _ _ => nofun) rfl).trans rfl)
      (leaf (.index rfl (.witness 3) (.numeral 3)) (fun _ _ _ => nofun) rfl)
      (leaf (.numeral 0) (fun _ _ _ => nofun) rfl), ← copiesTerm]
    refine congrArg some ((ev_copies_at policy collection invalid valuation rfl).trans ?_)
    change bGraph.copies three = _
    rw [bGraph_bag.copies, count_three]
    rfl
  · refine Composite.eval_of_evalHoles_none policy collection invalid valuation ?_
    rw [holes, BagOfAll.evalHoles_cons_of_value policy collection invalid valuation first,
      BagOfAll.evalHoles_cons_of_value policy collection invalid valuation second]
    exact BagOfAll.evalHoles_cons_of_none policy collection invalid valuation third

/-- No value when the selected branch or the condition reads a hole outside the
guarded domain, or when the condition is not a Boolean. Pinned TLC fails on
each of these three fixtures. On the non-Boolean condition, strict evaluation
gives the `Booleans` policy value. -/
private theorem selected_none :
    ifUndefined.evalSelected policy collection invalid valuation = none ∧
    ifConditionUndefined.evalSelected policy collection invalid valuation = none ∧
    ifNonBoolean.evalSelected policy collection invalid valuation = none ∧
    (ifNonBoolean.eval policy collection invalid valuation).isSome := by
  have undefined (composite : Composite) (holes : composite.holes = [holeAt composite 0])
      (bag : ev policy collection invalid valuation (holeAt composite 0).bag empty = .boolean true) :
      BagOfAll.assignHoles policy collection invalid valuation empty [] composite.holes = (empty, []) := by
    rw [holes, BagOfAll.assignHoles_cons_of_none policy collection invalid valuation
      (Hole.value_of_nonfunction policy collection invalid valuation bag (Value.asFunction_boolean true))]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Composite.evalSelected_of_assignHoles policy collection invalid valuation (undefined ifUndefined rfl rfl)]
    change BagOfAll.selectBranch policy collection invalid valuation _ _ (.ite (.boolean true) _ _) = _
    rw [sel_constant]
    exact BagOfAll.selectBranch_of_not_wellFormed policy collection invalid valuation (fun _ _ _ => nofun) rfl
  · rw [Composite.evalSelected_of_assignHoles policy collection invalid valuation
      (undefined ifConditionUndefined rfl rfl)]
    change BagOfAll.selectBranch policy collection invalid valuation _ _ (.ite (.eq false _ _) _ _) = _
    exact BagOfAll.selectBranch_ite_of_none policy collection invalid valuation
      (BagOfAll.selectBranch_of_not_wellFormed policy collection invalid valuation (fun _ _ _ => nofun) rfl)
  · change BagOfAll.selectBranch policy collection invalid valuation _ _ (.ite (.numeral 1) _ _) = _
    refine BagOfAll.selectBranch_ite_of_not_boolean policy collection invalid valuation
      (sel_leaf policy collection invalid valuation (fun _ _ _ => nofun) rfl) ?_
    change ¬ policy.booleans.IsBoolean (Value.integer (Int.ofNat 1))
    simp [Booleans.IsBoolean, Tagged.Policy.booleans, Value.integer_ne_boolean]
  · rw [Composite.eval_of_nil policy collection invalid valuation rfl]
    rfl

open Lean in
run_cmd do
  let declarations := [``root_agrees, ``parsed_copies, ``parsed_cardinality, ``parsed_nest,
    ``parsed_nestMap, ``parsed_capture, ``parsed_ifDefined, ``parsed_stateCopies, ``parsed_outside,
    ``selected_constant, ``selected_branch, ``selected_none,
    ``Bags.BagOfAll.markerSignature_standardId, ``Bags.BagOfAll.Hole.value_of_bag,
    ``Bags.BagOfAll.Hole.value_of_not_bag, ``Bags.BagOfAll.Hole.value_of_nonfunction,
    ``Bags.BagOfAll.evalHoles_cons_of_value, ``Bags.BagOfAll.evalHoles_cons_of_none,
    ``Bags.BagOfAll.Composite.eval_of_evalHoles, ``Bags.BagOfAll.Composite.eval_of_evalHoles_none,
    ``Bags.BagOfAll.Composite.eval_of_nil, ``Bags.BagOfAll.assignHoles_nil,
    ``Bags.BagOfAll.assignHoles_cons_of_value, ``Bags.BagOfAll.assignHoles_cons_of_none,
    ``Bags.BagOfAll.assignHoles_of_evalHoles, ``Bags.BagOfAll.selectBranch_ite_ofProp,
    ``Bags.BagOfAll.selectBranch_ite_of_not_boolean, ``Bags.BagOfAll.selectBranch_ite_of_none,
    ``Bags.BagOfAll.selectBranch_of_wellFormed, ``Bags.BagOfAll.selectBranch_of_not_wellFormed,
    ``Bags.BagOfAll.selectBranch_sound, ``Bags.BagOfAll.selectBranch_ite_eval,
    ``Bags.BagOfAll.Composite.evalSelected_of_assignHoles, ``Bags.BagOfAll.Composite.evalSelected_eq_of_eval]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Composed BagOfAll equations, hole and selected-branch laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.BagOfAllComposeSource
