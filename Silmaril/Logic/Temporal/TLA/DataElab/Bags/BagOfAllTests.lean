module

import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! `BagOfAll` calls checked by `Bags.BagOfAll.check` from the parsed
`Fixtures/BagOfAllSource.tla`, with their values proved over arbitrary fixed
policies and valuations. The meta checks bind the call to the pinned
declaration and body, and cover the origin, shape and level controls. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.BagOfAllSource

open Resolution Data.Tagged Bags
open Bags.BagOfAll (CheckedCall)

private meta abbrev root : ModuleId := "fixture/BagOfAllSource"

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def standards : TermElabM Standards := do
  let some bags := moduleUnit (include_str "Fixtures/standard/Bags.tla")
    | throwError "pinned Bags.tla has no closing line"
  return ⟨← parse (include_str "Fixtures/standard/Naturals.tla"), ← parse bags⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("Bags", bagsId)]

private def resolveFixture (source : Surface.Module) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM Checked := do
  ofExcept ((Bags.resolve (← standards) ((root, .parsed source links) :: sources) root).mapError reprStr)

private def fixture : TermElabM Surface.Module := parse (include_str "Fixtures/BagOfAllSource.tla")

private def unitOf (checked : Checked) (name : String) : TermElabM Nat := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  let .declared ⟨_, [.unit unit]⟩ := binding.id | throwError "{name} is not a top-level definition"
  return unit

private def callOf (checked : Checked) (name : String) :
    TermElabM (Except BagOfAll.Diagnostic CheckedCall) := do
  return BagOfAll.check checked (← unitOf checked name) 64

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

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
  | .enum args => return node ``Term.enum #[← terms args]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← terms args]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .external id arity _ args =>
    let proof ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[toExpr id, toExpr arity, proof, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

/-- Reify an accepted call. The kernel rechecks both scope proofs. -/
private def quoteCall (call : CheckedCall) : TermElabM Lean.Expr := do
  let scope ← Meta.mkEqRefl (toExpr true)
  return mkAppN (mkConst ``Bags.BagOfAll.CheckedCall.mk) #[toExpr call.site, ← quoteTerm call.bag,
    toExpr call.keySlot, ← quoteTerm call.map, scope, scope]

private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← fixture)
  match ← callOf checked name with
  | .ok call =>
    let unit ← unitOf checked name
    let path := if name == "LetBound" then [.unit unit, .body, .body] else [.unit unit, .body]
    unless call.site == ⟨root, path⟩ do throwError "{name}: wrong BagOfAll call site"
    quoteCall call
  | .error error => throwError "{name}: {reprStr error}"

private def decoyId : ModuleId := "fixture/decoy/Bags"

-- Pinned identity and body, origin, shape, level and capture controls.
run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let checked ← resolveFixture (← fixture)
  let some bags := checked.registry.moduleAt bagsId | throwError "missing pinned Bags"
  let some ofAll := bags.exports.find? (·.id == BagOfAll.standardId) | throwError "missing BagOfAll"
  unless ofAll.name == .ident "BagOfAll" && ofAll.kind == .operator &&
      ofAll.slots == [.operator 1, .expression] do
    throwError "unexpected BagOfAll declaration"
  -- `check` states the pinned `LOCAL Sum` (unit 8) and `BagOfAll` (unit 12)
  -- bodies through `Graph.bagOfAll`. A changed body fails here even under the same ID.
  let transcribed ← parse ("---- MODULE Bags ----\nLOCAL Sum(f) ==\n" ++
    "  LET DSum[S \\in SUBSET DOMAIN f] ==\n" ++
    "         LET elt == CHOOSE e \\in S : TRUE\n" ++
    "         IN  IF S = {} THEN 0\n" ++
    "                       ELSE f[elt] + DSum[S \\ {elt}]\n" ++
    "  IN  DSum[DOMAIN f]\n" ++
    "BagOfAll(F(_), B) ==\n" ++
    "  [e \\in {F(d) : d \\in BagToSet(B)} |->\n" ++
    "     Sum( [d \\in BagToSet(B) |-> IF F(d) = e THEN B[d] ELSE 0] ) ]\n====")
  unless reprStr [pinned.bags.units[8]?, pinned.bags.units[12]?] == reprStr (transcribed.units.map some) do
    throwError "pinned Sum and BagOfAll bodies differ from the transcribed contract"
  -- The ordinary Bags profile still has no denotation for a BagOfAll expression.
  let some nested := (checked.registry.moduleAt root).bind (·.bindingAt (.ident "Nested"))
    | throwError "missing Nested"
  let .error (.lowering ⟨_, .unsupported .letDeclaration⟩) := checked.lowerState 64 nested.id
    | throwError "LOCAL Sum acquired a denotation"
  -- `CopiesIn(1, BagOfAll(...))` is a call of `CopiesIn`, not of `BagOfAll`.
  let .error (.wrongOrigin _ outer) ← callOf checked "Nested" | throwError "a nested BagOfAll was accepted"
  unless outer == .declared ⟨bagsId, [.unit 14]⟩ do throwError "unexpected Nested origin {reprStr outer}"
  let .error (.notClosedState _) ← callOf checked "Primed" | throwError "a primed actual was accepted"
  let .error (.expectedCall _) ← callOf checked "B" | throwError "a non-call was accepted"
  -- The actual's free names keep their caller bindings: the pinned body's bound
  -- `d` and `e` do not capture the root's `d == 0` and `e == 7`.
  let .ok capture ← callOf checked "Capture" | throwError "Capture was rejected"
  let .tuple _ [.witness key, .numeral 0, .numeral 7] := capture.map
    | throwError "unexpected Capture actual {reprStr capture.map}"
  unless key == capture.keySlot do throwError "Capture ignores its parameter"
  let .ok constant ← callOf checked "Constant" | throwError "Constant was rejected"
  let .numeral 7 := constant.map | throwError "unexpected Constant actual"
  let .ok letBound ← callOf checked "LetBound" | throwError "LetBound was rejected"
  let .numeral 5 := letBound.map | throwError "unexpected LetBound actual"
  let .ok named ← callOf checked "Named" | throwError "Named was rejected"
  let .tuple _ [.witness a, .witness b] := named.map | throwError "unexpected Named actual"
  unless a == named.keySlot && b == named.keySlot do throwError "Named ignores its parameter"
  let .ok state ← callOf checked "StateMap" | throwError "StateMap was rejected"
  let .flexible xId := state.map | throwError "unexpected StateMap actual"
  unless xId == .declared ⟨root, [.unit 0, .member 0]⟩ do throwError "StateMap does not read x: {reprStr xId}"
  -- A fixture-level `Sum` is a different declaration from the LOCAL one.
  if (checked.registry.moduleAt root).any (fun m => m.references.any (·.2.target == .declared ⟨bagsId, [.unit 8]⟩)) then
    throwError "the root reached LOCAL Sum"
  -- A module named Bags under another identity does not supply BagOfAll.
  let decoy ← parse "---- MODULE Bags ----\nBagOfAll(F(_), B) == 15\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Bags\n" ++
    "Out == BagOfAll(LAMBDA n : n, 15)\n====")
  let decoyChecked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Bags", decoyId)]
  let .error (.wrongOrigin _ origin) ← callOf decoyChecked "Out" | throwError "a decoy BagOfAll was accepted"
  unless origin == .declared ⟨decoyId, [.unit 0]⟩ do throwError "unexpected decoy origin"
  -- A root declaration named BagOfAll is not the pinned operator.
  let own ← parse ("---- MODULE Own ----\nEXTENDS Naturals\nBagOfAll(F(_), B) == B\n" ++
    "Out == BagOfAll(LAMBDA n : n, 15)\n====")
  let .error (.wrongOrigin _ origin) ← callOf (← resolveFixture own [] [("Naturals", Sequences.naturalsId)]) "Out"
    | throwError "a root BagOfAll was accepted"
  unless origin == .declared ⟨root, [.unit 0]⟩ do throwError "unexpected root origin"
  -- A binary LAMBDA does not fit the unary operator slot.
  let binary ← parse ("---- MODULE Binary ----\nEXTENDS Bags\n" ++
    "Out == BagOfAll(LAMBDA a, b : a, [n \\in {1} |-> 1])\n====")
  if let .ok _ := Bags.resolve pinned [(root, .parsed binary imports)] root then
    throwError "a binary LAMBDA resolved"
  logInfo "Pinned BagOfAll identity and body, origin, shape, level and capture controls passed"

end

private def identity : CheckedCall := by_elab emit "Identity"
private def merge : CheckedCall := by_elab emit "Merge"
private def shift : CheckedCall := by_elab emit "Shift"
private def named : CheckedCall := by_elab emit "Named"
private def capture : CheckedCall := by_elab emit "Capture"
private def constant : CheckedCall := by_elab emit "Constant"
private def letBound : CheckedCall := by_elab emit "LetBound"
private def stateMap : CheckedCall := by_elab emit "StateMap"
private def emptyMap : CheckedCall := by_elab emit "EmptyMap"
private def nonFunction : CheckedCall := by_elab emit "NonFunction"
private def zeroMember : CheckedCall := by_elab emit "ZeroMember"
private def infiniteBag : CheckedCall := by_elab emit "InfiniteBag"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

private noncomputable abbrev ev (term : BagOfAll.Expr) (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy invalid) valuation w

private theorem ev_function {site : Site} {binder : BindingId} {slot : Nat} {bound body : BagOfAll.Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation (.function rfl site binder slot bound body) w =
      .function (Graph.ofFn s fun x => ev policy collection invalid valuation body (withWitness w slot x)) := by
  change (policy.collectionOperations collection).function (ev policy collection invalid valuation bound w)
    (fun x => ev policy collection invalid valuation body (withWitness w slot x)) = _
  rw [hb]
  simp [Tagged.Policy.collectionOperations]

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

/-- Every accepted call on `B` pushes `bGraph` forward along its evaluated actual. -/
private theorem eval_b (call : CheckedCall)
    (bag : call.evalBag policy collection invalid valuation = .function bGraph) :
    call.eval policy collection invalid valuation =
      some (.function (bGraph.bagOfAll (call.evalMap policy collection invalid valuation))) :=
  call.eval_of_bag policy collection invalid valuation bag bGraph_bag bGraph_finite

private theorem result_bag (F : Value.{u} → Value.{u}) : (bGraph.bagOfAll F).IsBag :=
  bGraph_bag.bagOfAll_of_finite bGraph_finite

private theorem result_cardinality (F : Value.{u} → Value.{u}) : (bGraph.bagOfAll F).bagCardinality = some 6 := by
  rw [bGraph_bag.bagCardinality_bagOfAll bGraph_finite, bGraph_cardinality]

/-! ### The parsed fixture -/

/-- `BagOfAll(LAMBDA n : n, B) = B`. -/
private theorem parsed_identity :
    identity.eval policy collection invalid valuation = some (.function bGraph) := by
  rw [eval_b policy collection invalid valuation identity (ev_b policy collection invalid valuation)]
  have : identity.evalMap policy collection invalid valuation = id := by
    funext k
    rfl
  rw [this, bGraph_bag.bagOfAll_id]

/-- `BagOfAll(LAMBDA n : n = 1, B)` merges the two and three copies of `2`
and `3` into five copies of `FALSE`, and keeps one copy of `TRUE`. -/
private theorem parsed_merge : ∃ h : Graph.{u},
    merge.eval policy collection invalid valuation = some (.function h) ∧ h.IsBag ∧
      h.count (.boolean true) = 1 ∧ h.count (.boolean false) = 5 ∧ h.count one = 0 ∧
      h.bagCardinality = some 6 := by
  have map : merge.evalMap policy collection invalid valuation = fun k => policy.booleans.ofProp (k = one) := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation merge (ev_b policy collection invalid valuation),
    result_bag _, ?_, ?_, ?_, result_cardinality _⟩ <;>
  · rw [count_pushforward, map]
    simp [Booleans.ofProp, Tagged.Policy.booleans, integer_ne, Value.boolean_injective.eq_iff,
      (Value.integer_ne_boolean _ _).symm]

/-- `BagOfAll(LAMBDA n : n + 10, B)` is injective on `B` and keeps each count. -/
private theorem parsed_shift : ∃ h : Graph.{u},
    shift.eval policy collection invalid valuation = some (.function h) ∧ h.IsBag ∧
      h.count (.integer 11) = 1 ∧ h.count (.integer 12) = 2 ∧ h.count (.integer 13) = 3 ∧
      h.count one = 0 ∧ h.bagCardinality = some 6 := by
  have map : shift.evalMap policy collection invalid valuation = fun k => Value.add policy.numeric k (.integer 10) := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation shift (ev_b policy collection invalid valuation),
    result_bag _, ?_, ?_, ?_, ?_, result_cardinality _⟩ <;>
  · rw [count_pushforward, map]
    simp [integer_ne]

/-- A bare operator name, `Tag(n) == <<n, n>>`, is applied to each key. -/
private theorem parsed_named : ∃ h : Graph.{u},
    named.eval policy collection invalid valuation = some (.function h) ∧
      h.count (.tuple [two, two]) = 2 ∧ h.count (.tuple [three, three]) = 3 ∧
      h.count (.tuple [one, two]) = 0 := by
  have map : named.evalMap policy collection invalid valuation = fun k => .tuple [k, k] := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation named (ev_b policy collection invalid valuation),
    ?_, ?_, ?_⟩ <;>
  · rw [count_pushforward, map]
    simp [integer_ne, Value.tuple_injective.eq_iff]

/-- The actual's free `d` and `e` are the caller's `d == 0` and `e == 7`, not
the pinned body's bound names. -/
private theorem parsed_capture : ∃ h : Graph.{u},
    capture.eval policy collection invalid valuation = some (.function h) ∧
      h.count (.tuple [three, .integer 0, .integer 7]) = 3 ∧
      h.count (.tuple [three, three, .integer 7]) = 0 := by
  have map : capture.evalMap policy collection invalid valuation =
      fun k => .tuple [k, .integer 0, .integer 7] := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation capture (ev_b policy collection invalid valuation),
    ?_, ?_⟩ <;>
  · rw [count_pushforward, map]
    simp [integer_ne, Value.tuple_injective.eq_iff]

open Classical in
/-- A constant actual sends every copy to one value. -/
private theorem constant_counts (c : Value.{u}) (v : Value.{u}) :
    (bGraph.bagOfAll fun _ => c).count v = if v = c then 6 else 0 := by
  rw [count_pushforward]
  by_cases hv : v = c
  · subst hv
    simp
  · simp [hv, Ne.symm hv]

open Classical in
/-- `BagOfAll(LAMBDA n : e, B)` has six copies of `7` and nothing else. -/
private theorem parsed_constant : ∃ h : Graph.{u},
    constant.eval policy collection invalid valuation = some (.function h) ∧
      ∀ v, h.count v = if v = .integer 7 then 6 else 0 := by
  have map : constant.evalMap policy collection invalid valuation = fun _ => .integer 7 := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation constant (ev_b policy collection invalid valuation),
    fun v => ?_⟩
  rw [map, constant_counts]

open Classical in
/-- A `LET` definition around the call is visible to the actual. -/
private theorem parsed_letBound : ∃ h : Graph.{u},
    letBound.eval policy collection invalid valuation = some (.function h) ∧
      ∀ v, h.count v = if v = .integer 5 then 6 else 0 := by
  have map : letBound.evalMap policy collection invalid valuation = fun _ => .integer 5 := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation letBound (ev_b policy collection invalid valuation),
    fun v => ?_⟩
  rw [map, constant_counts]

open Classical in
/-- A state-level actual reads the caller's variable `x`. -/
private theorem parsed_stateMap : ∃ h : Graph.{u},
    stateMap.eval policy collection invalid valuation = some (.function h) ∧
      ∀ v, h.count v = if v = valuation.flexible (.declared ⟨"fixture/BagOfAllSource", [.unit 0, .member 0]⟩) then 6 else 0 := by
  have map : stateMap.evalMap policy collection invalid valuation =
      fun _ => valuation.flexible (.declared ⟨"fixture/BagOfAllSource", [.unit 0, .member 0]⟩) := by
    funext k
    rfl
  refine ⟨_, eval_b policy collection invalid valuation stateMap (ev_b policy collection invalid valuation),
    fun v => ?_⟩
  rw [map, constant_counts]

/-- `BagOfAll(LAMBDA n : n, EmptyBag) = EmptyBag`. -/
private theorem parsed_emptyMap :
    emptyMap.eval policy collection invalid valuation = some (.function (Graph.setToBag SetData.empty)) := by
  have bag : emptyMap.evalBag policy collection invalid valuation = .function (Graph.setToBag SetData.empty) :=
    ev_function policy collection invalid valuation (s := SetData.enum []) rfl
  rw [emptyMap.eval_of_bag policy collection invalid valuation bag (Graph.isBag_setToBag _)
    (by rw [Graph.domain_setToBag]; exact SetData.finite_enum []), Graph.bagOfAll_emptyBag]

/-- A non-function, a zero multiplicity and an infinite domain are outside the interpretation. -/
private theorem parsed_outside :
    nonFunction.eval policy collection invalid valuation = none ∧
    zeroMember.eval policy collection invalid valuation = none ∧
    infiniteBag.eval policy collection invalid valuation = none := by
  refine ⟨nonFunction.eval_of_nonfunction policy collection invalid valuation rfl
    (Value.asFunction_boolean true), ?_, ?_⟩
  · refine zeroMember.eval_of_not_bag policy collection invalid valuation
      (ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl) fun h => ?_
    obtain ⟨n, pos, eq⟩ := h.1 one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : (0 : Int) = n := Value.integer_injective eq
    omega
  · refine infiniteBag.eval_of_not_bag policy collection invalid valuation
      (ev_function policy collection invalid valuation (s := SetData.naturals) rfl) fun h => ?_
    exact SetData.not_finite_naturals (by simpa using h.2)

open Lean in
run_cmd do
  let declarations := [``parsed_identity, ``parsed_merge, ``parsed_shift, ``parsed_named,
    ``parsed_capture, ``parsed_constant, ``parsed_letBound, ``parsed_stateMap, ``parsed_emptyMap,
    ``parsed_outside, ``bGraph_cardinality,
    ``Graph.domain_bagOfAll, ``Graph.count_fiberCopies, ``Graph.count_bagOfAll,
    ``Graph.count_bagOfAll_of_not_mem, ``Graph.partialCount_enum, ``Graph.count_bagOfAll_enum,
    ``Graph.IsBag.bagOfAll, ``Graph.IsBag.bagOfAll_of_finite, ``Graph.count_bagOfAll_of_injOn,
    ``Graph.IsBag.bagOfAll_id, ``Graph.bagOfAll_emptyBag, ``Graph.IsBag.bagCardinality_bagOfAll,
    ``Graph.IsBag.bagOfAll_comp, ``Graph.IsBag.bagOfAll_bagSum, ``Graph.bagOfAll_reference,
    ``Graph.bagOfAll_reference_unique, ``Value.bagOfAll_function, ``Value.bagOfAll_undefined,
    ``Value.bagOfAll_nonfunction, ``Bags.BagOfAll.CheckedCall.eval_of_bag,
    ``Bags.BagOfAll.CheckedCall.eval_of_not_bag, ``Bags.BagOfAll.CheckedCall.eval_of_nonfunction]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "BagOfAll source equations, pushforward laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.BagOfAllSource
