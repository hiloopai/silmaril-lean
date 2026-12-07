module

import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

namespace Silmaril.Logic.Temporal.TLA.DataElab.BagsSource

open Resolution Data.Tagged Bags

private abbrev Expr := Term signature .collections
private meta abbrev root : ModuleId := "fixture/BagsSource"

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

private def lower (checked : Checked) (name : String) : TermElabM Expr := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  let result ← ofExcept ((checked.lowerState 48 binding.id).mapError reprStr)
  return result.term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.Quantifier
deriving instance ToExpr for BinderMap
deriving instance ToExpr for Bounded
deriving instance ToExpr for BinderPattern

private partial def quoteTerm (term : Expr) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``signature) (mkConst ``Fragment.collections)
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .mem negated element set =>
    return node ``Term.mem #[toExpr negated, ← quoteTerm element, ← quoteTerm set]
  | .not arg => return node ``Term.not #[← quoteTerm arg]
  | .ite c yes no => return node ``Term.ite #[← quoteTerm c, ← quoteTerm yes, ← quoteTerm no]
  | .enum args => return node ``Term.enum #[← terms args]
  | .setUnion _ l r => return node ``Term.setUnion #[enabled, ← quoteTerm l, ← quoteTerm r]
  | .graphDomain _ arg => return node ``Term.graphDomain #[enabled, ← quoteTerm arg]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .external id arity _ args =>
    let proof ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[toExpr id, toExpr arity, proof, ← terms args]
  | .junction kind args => return node ``Term.junction #[toExpr kind, ← terms args]
  | .subsetEq _ l r => return node ``Term.subsetEq #[enabled, ← quoteTerm l, ← quoteTerm r]
  | .filter slot bound body => return node ``Term.filter #[toExpr slot, ← quoteTerm bound, ← quoteTerm body]
  | .image slot bound body => return node ``Term.image #[toExpr slot, ← quoteTerm bound, ← quoteTerm body]
  | .functionSet _ site domain range =>
    return node ``Term.functionSet #[enabled, toExpr site, ← quoteTerm domain, ← quoteTerm range]
  | .bounded _ kind groups body =>
    let patterns := mkApp (mkConst ``List [0]) (mkConst ``BinderPattern)
    let groupType ← Meta.mkAppM ``Prod #[patterns, head ``Term]
    let quoted ← groups.mapM fun (ps, domain) => do
      Meta.mkAppOptM ``Prod.mk #[patterns, head ``Term, toExpr ps, ← quoteTerm domain]
    return node ``Term.bounded #[enabled, toExpr kind, ← Meta.mkListLit groupType quoted, ← quoteTerm body]
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← parse (include_str "Fixtures/BagsSource.tla"))
  quoteTerm (← lower checked name)

private def decoyId : ModuleId := "fixture/decoy/Bags"

private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse ("---- MODULE Bags ----\nSetToBag(S) == 7\nB1 (+) B2 == 4\n" ++
    "CopiesIn(e, B) == 5\nBagCardinality(B) == 9\nIsABag(B) == 11\nB1 (-) B2 == 12\n" ++
    "B1 \\sqsubseteq B2 == 13\nBagUnion(S) == 14\n====")
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Bags\n" ++
    "OtherCount == BagCardinality(SetToBag({}))\nOtherCopies == CopiesIn(2, SetToBag({2}) (+) SetToBag({2}))\n" ++
    "OtherIsBag == IsABag(SetToBag({}))\nOtherDiff == SetToBag({2}) (-) SetToBag({2})\n" ++
    "OtherSub == SetToBag({2}) \\sqsubseteq SetToBag({})\nOtherUnion == BagUnion({SetToBag({2})})\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Bags", decoyId)]
  let uses := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  for unit in [0, 1, 2, 3, 4, 5, 6, 7] do
    unless uses.contains (.declared ⟨decoyId, [.unit unit]⟩) do
      throwError "decoy declaration {unit} is not the resolved origin"
  if uses.any (fun id => match id with | .declared site => site.moduleId == bagsId | _ => false) then
    throwError "a decoy reference resolved to the pinned Bags module"
  quoteTerm (← lower checked name)

run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let source ← parse (include_str "Fixtures/BagsSource.tla")
  let checked ← resolveFixture source
  let some bags := checked.registry.moduleAt bagsId | throwError "missing pinned Bags"
  let expected : List (Nat × String) := [(1, "IsABag"), (2, "BagToSet"), (3, "SetToBag"), (4, "BagIn"),
    (5, "EmptyBag"), (9, "BagUnion"), (11, "SubBag"), (12, "BagOfAll"), (13, "BagCardinality"),
    (14, "CopiesIn")]
  for (unit, name) in expected do
    unless bags.exports.any (fun b => b.id == .declared ⟨bagsId, [.unit unit]⟩ && b.name == .ident name) do
      throwError "unexpected pinned Bags declaration at unit {unit}"
  unless bags.exports.any (fun b => b.id == .declared ⟨bagsId, [.unit 6]⟩ &&
      b.name == .symbol .infix "\\oplus" && b.slots == [.expression, .expression]) do
    throwError "unexpected pinned (+) declaration"
  for (unit, symbol) in [(7, "\\ominus"), (10, "\\sqsubseteq")] do
    unless bags.exports.any (fun b => b.id == .declared ⟨bagsId, [.unit unit]⟩ &&
        b.name == .symbol .infix symbol && b.slots == [.expression, .expression]) do
      throwError "unexpected pinned {symbol} declaration"
  -- `(-)`, `\sqsubseteq` and `IsABag` expand their own bodies.
  let .function _ diffSite _ _ _ _ ← lower checked "Diff" | throwError "unexpected (-) term"
  unless diffSite == ⟨bagsId, [.unit 7, .body, .body]⟩ do throwError "(-) did not expand its own body"
  let .junction .conjunction [.subsetEq .., .bounded ..] ← lower checked "ReflSub"
    | throwError "unexpected \\sqsubseteq term"
  let .mem false _ (.functionSet _ isBagSite _ _) ← lower checked "LeftBag" | throwError "unexpected IsABag term"
  unless isBagSite == ⟨bagsId, [.unit 1, .body, .operand 1]⟩ do
    throwError "IsABag did not expand its own body: {reprStr isBagSite}"
  -- LOCAL Sum (unit 8) and the LOCAL INSTANCE are not exported.
  if bags.exports.any (fun b => b.id == .declared ⟨bagsId, [.unit 8]⟩) then
    throwError "LOCAL Sum is visible"
  let some card := bags.exports.find? (·.id == bagCardinalityId) | throwError "missing BagCardinality"
  unless card.name == .ident "BagCardinality" && card.kind == .operator && card.slots == [.expression] do
    throwError "unexpected BagCardinality declaration"
  let .eq false (.external actualCard 1 _ [_]) (.numeral 3) ← lower checked "Total"
    | throwError "unexpected BagCardinality term"
  unless actualCard == bagCardinalityId do throwError "unexpected BagCardinality identity"
  let .function _ setToBag _ _ (.boolean true) (.numeral 1) ← lower checked "NonSetToBag"
    | throwError "unexpected SetToBag term"
  unless setToBag == ⟨bagsId, [.unit 3, .body]⟩ do throwError "SetToBag did not expand its own body"
  let .error ⟨_, .duplicateModuleId _⟩ := Bags.resolve pinned
      [(root, .parsed source imports), (bagsId, .signature "Bags" [] [])] root
    | throwError "caller input replaced the reserved Bags module"
  let foreign ← parse "---- MODULE Foreign ----\nEXTENDS Bags\nCount == BagCardinality(TRUE)\n===="
  let other ← resolveFixture foreign
    [(decoyId, .signature "Bags" [] [.operator (.ident "BagCardinality") [.expression]])]
    [("Bags", decoyId)]
  let foreignResult := other.lowerState 48 (.declared ⟨root, [.unit 0]⟩)
  let .error (.levels ⟨_, .missingExternalSignature rejected⟩) := foreignResult
    | throwError "unexpected result for foreign signature: {reprStr (foreignResult.map (·.term))}"
  unless rejected == .declared ⟨decoyId, [.member 0]⟩ do throwError "unexpected rejected signature ID"
  let ofAll ← parse "---- MODULE OfAll ----\nEXTENDS Bags\nOut == BagOfAll(LAMBDA d : d, EmptyBag)\n===="
  let ofAllChecked ← resolveFixture ofAll
  let ofAllResult := ofAllChecked.lowerState 48 (.declared ⟨root, [.unit 0]⟩)
  let .error (.lowering ⟨_, .unsupported .letDeclaration⟩) := ofAllResult
    | throwError "LOCAL Sum acquired a denotation: {reprStr (ofAllResult.map (·.term))}"
  -- `BagUnion` (unit 9) has a direct interpretation. Bind it to the pinned
  -- body: units 8 and 9 must be exactly the transcribed `LOCAL Sum` and
  -- `BagUnion` definitions that `SetData.bagUnion` and its reference theorems state.
  let transcribed ← parse ("---- MODULE Bags ----\nLOCAL Sum(f) ==\n" ++
    "  LET DSum[S \\in SUBSET DOMAIN f] ==\n" ++
    "         LET elt == CHOOSE e \\in S : TRUE\n" ++
    "         IN  IF S = {} THEN 0\n" ++
    "                       ELSE f[elt] + DSum[S \\ {elt}]\n" ++
    "  IN  DSum[DOMAIN f]\n" ++
    "BagUnion(S) ==\n" ++
    "  [e \\in UNION {BagToSet(B) : B \\in S} |->\n" ++
    "    Sum( [B \\in S |-> IF BagIn(e, B) THEN B[e] ELSE 0] ) ]\n====")
  let pinnedUnits := pinned.bags.units.drop 8 |>.take 2
  unless pinnedUnits.length == 2 && reprStr pinnedUnits == reprStr transcribed.units do
    throwError "pinned Sum and BagUnion bodies differ from the transcribed contract"
  let some union := bags.exports.find? (·.id == bagUnionId) | throwError "missing BagUnion"
  unless union.name == .ident "BagUnion" && union.kind == .operator && union.slots == [.expression] do
    throwError "unexpected BagUnion declaration"
  let .external actualUnion 1 _ [.enum [_, _, _]] ← lower checked "Union"
    | throwError "unexpected BagUnion term"
  unless actualUnion == bagUnionId do throwError "unexpected BagUnion identity"
  -- A fixture-level `Sum` is a different declaration from the LOCAL one.
  let .eq false (.numeral 0) (.numeral 0) ← lower checked "SumShadow"
    | throwError "the fixture Sum did not keep its own body"
  logInfo "Pinned Bags IDs, BagUnion body binding, body expansion, wrong-origin signatures and unsupported Sum controls passed"

end

private def both : Expr := by_elab emit "Both"
private def twiceTwo : Expr := by_elab emit "TwiceTwo"
private def onceOne : Expr := by_elab emit "OnceOne"
private def total : Expr := by_elab emit "Total"
private def absent : Expr := by_elab emit "Absent"
private def member : Expr := by_elab emit "Member"
private def nonMember : Expr := by_elab emit "NonMember"
private def emptyCount : Expr := by_elab emit "EmptyCount"
private def emptyCopies : Expr := by_elab emit "EmptyCopies"
private def nonFunctionCardinality : Expr := by_elab emit "NonFunctionCardinality"
private def zeroCardinality : Expr := by_elab emit "ZeroCardinality"
private def infiniteCardinality : Expr := by_elab emit "InfiniteCardinality"
private def nonFunctionCopies : Expr := by_elab emit "NonFunctionCopies"
private def nonSetToBag : Expr := by_elab emit "NonSetToBag"
private def decoyCount : Expr := by_elab emitDecoy "OtherCount"
private def decoyCopies : Expr := by_elab emitDecoy "OtherCopies"
private def decoyIsBag : Expr := by_elab emitDecoy "OtherIsBag"
private def decoyDiff : Expr := by_elab emitDecoy "OtherDiff"
private def decoySub : Expr := by_elab emitDecoy "OtherSub"
private def decoyUnion : Expr := by_elab emitDecoy "OtherUnion"
private def diff : Expr := by_elab emit "Diff"
private def diffOne : Expr := by_elab emit "DiffOne"
private def diffTwo : Expr := by_elab emit "DiffTwo"
private def diffThree : Expr := by_elab emit "DiffThree"
private def diffThreeOut : Expr := by_elab emit "DiffThreeOut"
private def diffFour : Expr := by_elab emit "DiffFour"
private def diffTotal : Expr := by_elab emit "DiffTotal"
private def diffBag : Expr := by_elab emit "DiffBag"
private def selfDiff : Expr := by_elab emit "SelfDiff"
private def emptyDiff : Expr := by_elab emit "EmptyDiff"
private def zeroDiff : Expr := by_elab emit "ZeroDiff"
private def diffSub : Expr := by_elab emit "DiffSub"
private def countSub : Expr := by_elab emit "CountSub"
private def domainSub : Expr := by_elab emit "DomainSub"
private def emptySub : Expr := by_elab emit "EmptySub"
private def reflSub : Expr := by_elab emit "ReflSub"
private def infiniteSub : Expr := by_elab emit "InfiniteSub"
private def leftBag : Expr := by_elab emit "LeftBag"
private def emptyIsBag : Expr := by_elab emit "EmptyIsBag"
private def zeroNotBag : Expr := by_elab emit "ZeroNotBag"
private def booleanNotBag : Expr := by_elab emit "BooleanNotBag"
private def zeroSub : Expr := by_elab emit "ZeroSub"
private def nonFunctionIsBag : Expr := by_elab emit "NonFunctionIsBag"
private def sumShadow : Expr := by_elab emit "SumShadow"
private def union : Expr := by_elab emit "Union"
private def unionOne : Expr := by_elab emit "UnionOne"
private def unionTwo : Expr := by_elab emit "UnionTwo"
private def unionThree : Expr := by_elab emit "UnionThree"
private def unionAbsent : Expr := by_elab emit "UnionAbsent"
private def unionTotal : Expr := by_elab emit "UnionTotal"
private def unionIsBag : Expr := by_elab emit "UnionIsBag"
private def unionSum : Expr := by_elab emit "UnionSum"
private def duplicateUnion : Expr := by_elab emit "DuplicateUnion"
private def duplicateNotSum : Expr := by_elab emit "DuplicateNotSum"
private def emptyUnion : Expr := by_elab emit "EmptyUnion"
private def emptyMemberUnion : Expr := by_elab emit "EmptyMemberUnion"
private def singleUnion : Expr := by_elab emit "SingleUnion"
private def infiniteMemberUnion : Expr := by_elab emit "InfiniteMemberUnion"
private def nonSetUnion : Expr := by_elab emit "NonSetUnion"
private def zeroMemberUnion : Expr := by_elab emit "ZeroMemberUnion"
private def nonFunctionUnion : Expr := by_elab emit "NonFunctionUnion"
private def infiniteUnion : Expr := by_elab emit "InfiniteUnion"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

private noncomputable abbrev ev (term : Expr) (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy invalid) valuation w

private noncomputable def eval (term : Expr) : Value.{u} :=
  ev policy collection invalid valuation term (fun _ => .set .empty)

/-! Each lemma covers every expansion of one pinned body shape, for arbitrary
operand terms whose values are independent of the enclosing witnesses. -/

private theorem ev_function {site : Site} {binder : BindingId} {slot : Nat} {bound body : Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation (.function rfl site binder slot bound body) w =
      .function (Graph.ofFn s fun x => ev policy collection invalid valuation body (withWitness w slot x)) := by
  change (policy.collectionOperations collection).function (ev policy collection invalid valuation bound w)
    (fun x => ev policy collection invalid valuation body (withWitness w slot x)) = _
  rw [hb]
  simp [Tagged.Policy.collectionOperations]

/-- `SetToBag(S) == [e \in S |-> 1]`. -/
private theorem ev_setToBag {site : Site} {binder : BindingId} {slot : Nat} {bound : Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation (.function rfl site binder slot bound (.numeral 1)) w =
      .function (Graph.setToBag s) :=
  ev_function policy collection invalid valuation hb

private theorem ev_domain {operand : Expr} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ev policy collection invalid valuation operand w = .function g) :
    ev policy collection invalid valuation (.graphDomain rfl operand) w = .set g.domain := by
  change Value.domain policy.numeric (ev policy collection invalid valuation operand w) = _
  rw [hg, Value.domain_function]

private def copiesTerm (key bag : Expr) : Expr :=
  .ite (.mem false key (.graphDomain rfl bag)) (.index rfl bag key) (.numeral 0)

/-- `CopiesIn(e, B) == IF BagIn(e, B) THEN B[e] ELSE 0`, after expanding
`BagIn` and `BagToSet`. -/
private theorem ev_copies {bag key : Expr} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ev policy collection invalid valuation bag w = .function g) :
    ev policy collection invalid valuation (copiesTerm key bag) w = g.copies (ev policy collection invalid valuation key w) := by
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

private abbrev addId : BindingId := .declared ⟨Sequences.naturalsId, [.unit 1]⟩

/-- The pinned `(+)` body after expanding `DOMAIN` and the conditional summands. -/
private theorem ev_bagSum {site : Site} {binder : BindingId} {slot : Nat} {left right : Expr}
    {admitted : signature addId = some 2} {g h : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ∀ w, ev policy collection invalid valuation left w = .function g)
    (hh : ∀ w, ev policy collection invalid valuation right w = .function h) :
    ev policy collection invalid valuation (.function rfl site binder slot
      (.setUnion rfl (.graphDomain rfl left) (.graphDomain rfl right))
      (.external addId 2 admitted
        [.ite (.mem false (.witness slot) (.graphDomain rfl left)) (.index rfl left (.witness slot)) (.numeral 0),
         .ite (.mem false (.witness slot) (.graphDomain rfl right)) (.index rfl right (.witness slot))
          (.numeral 0)])) w =
      .function (Graph.bagSum policy.numeric g h) := by
  have bound : ev policy collection invalid valuation
      (.setUnion rfl (.graphDomain rfl left) (.graphDomain rfl right)) w = .set (g.domain.union h.domain) := by
    change (policy.collectionOperations collection).setUnion
      (ev policy collection invalid valuation (.graphDomain rfl left) w)
      (ev policy collection invalid valuation (.graphDomain rfl right) w) = _
    rw [ev_domain policy collection invalid valuation (hg w), ev_domain policy collection invalid valuation (hh w),
      Tagged.Policy.setUnion_set]
  rw [ev_function policy collection invalid valuation bound]
  congr 2
  funext x
  change Value.add policy.numeric
    (ev policy collection invalid valuation (copiesTerm (.witness slot) left) (withWitness w slot x))
    (ev policy collection invalid valuation (copiesTerm (.witness slot) right) (withWitness w slot x)) = _
  rw [ev_copies policy collection invalid valuation (hg _), ev_copies policy collection invalid valuation (hh _)]
  change Value.add _ (g.copies (withWitness w slot x slot)) (h.copies (withWitness w slot x slot)) = _
  simp [withWitness]

private theorem ev_eq {left right : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.eq false left right) w =
      policy.booleans.ofProp (ev policy collection invalid valuation left w =
        ev policy collection invalid valuation right w) := rfl

private theorem ev_mem {element set : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.mem false element set) w =
      policy.booleans.ofProp (Value.mem (ev policy collection invalid valuation element w)
        (ev policy collection invalid valuation set w)) := rfl

open Classical in
private theorem ev_not {arg : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.not arg) w =
      (let value := ev policy collection invalid valuation arg w
       if policy.booleans.IsBoolean value then policy.booleans.ofProp (¬ policy.booleans.holds value)
       else policy.booleans.invalid .negation [value]) := rfl

private theorem ofProp_true {p : Prop} (h : p) : policy.booleans.ofProp p = .boolean true := by
  simp [Booleans.ofProp, Tagged.Policy.booleans, h]

/-! ### The parsed fixture -/

private theorem cardinalityAdmitted : signature bagCardinalityId = some 1 := rfl

private def cardinalityTerm (bag : Expr) : Expr := .external bagCardinalityId 1 cardinalityAdmitted [bag]

/-- The checked expansions, exposed as equations between closed lowered terms. -/
private theorem shapes :
    twiceTwo = .eq false (copiesTerm (.numeral 2) both) (.numeral 2) ∧
    onceOne = .eq false (copiesTerm (.numeral 1) both) (.numeral 1) ∧
    absent = .eq false (copiesTerm (.numeral 3) both) (.numeral 0) ∧
    total = .eq false (cardinalityTerm both) (.numeral 3) ∧
    member = .mem false (.numeral 2) (.graphDomain rfl both) ∧
    nonMember = .not (.mem false (.numeral 3) (.graphDomain rfl both)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable abbrev one : Value.{u} := .integer 1
private noncomputable abbrev two : Value.{u} := .integer 2
private noncomputable abbrev three : Value.{u} := .integer 3

/-- The denotation of `SetToBag({1, 2}) (+) SetToBag({2})`. -/
private noncomputable abbrev bothGraph (numeric : Unspecified.{u}) : Graph.{u} :=
  Graph.bagSum numeric (Graph.setToBag (SetData.enum [one, two])) (Graph.setToBag (SetData.enum [two]))

private theorem ev_both (w : Nat → Value.{u}) :
    ev policy collection invalid valuation both w = .function (bothGraph policy.numeric) :=
  ev_bagSum policy collection invalid valuation
    (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl)
    (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two]) rfl)

private theorem integer_ne {a b : Int} (h : a ≠ b) : Value.integer.{u} a ≠ Value.integer b :=
  fun e => h (Value.integer_injective e)

/-- `2` has two copies, `1` one, and the absent `3` none. -/
private theorem both_counts (numeric : Unspecified.{u}) :
    (bothGraph numeric).count two = 2 ∧ (bothGraph numeric).count one = 1 ∧
      (bothGraph numeric).count three = 0 := by
  simp only [bothGraph, Graph.count_bagSum numeric (Graph.isBag_setToBag _) (Graph.isBag_setToBag _),
    Graph.count_setToBag, SetData.mem_enum, List.mem_cons, List.not_mem_nil, or_false]
  simp [integer_ne]

private theorem both_cardinality (numeric : Unspecified.{u}) : (bothGraph numeric).bagCardinality = some 3 := by
  have pair : (Graph.setToBag (SetData.enum [one.{u}, two])).bagCardinality = some 2 := by
    rw [Graph.bagCardinality_setToBag (SetData.finite_enum _), SetData.cardinality_enum]
    simp [List.toFinset_cons, Finset.card_insert_of_notMem, integer_ne]
  have single : (Graph.setToBag (SetData.enum [two.{u}])).bagCardinality = some 1 := by
    rw [Graph.bagCardinality_setToBag (SetData.finite_enum _), SetData.cardinality_enum]
    simp
  exact Graph.bagCardinality_bagSum numeric pair single

private theorem ev_copies_both (key : Expr) (w : Nat → Value.{u}) :
    ev policy collection invalid valuation (copiesTerm key both) w =
      (bothGraph policy.numeric).copies (ev policy collection invalid valuation key w) :=
  ev_copies policy collection invalid valuation (ev_both policy collection invalid valuation w)

private theorem copies_both (x : Value.{u}) :
    (bothGraph policy.numeric).copies x = .integer ((bothGraph policy.numeric).count x) :=
  (Graph.isBag_setToBag _).bagSum policy.numeric (Graph.isBag_setToBag _) |>.copies x

/-- `CopiesIn(2, SetToBag({1, 2}) (+) SetToBag({2})) = 2`, and the companion count checks. -/
private theorem parsed_counts :
    eval policy collection invalid valuation twiceTwo = .boolean true ∧
    eval policy collection invalid valuation onceOne = .boolean true ∧
    eval policy collection invalid valuation absent = .boolean true := by
  obtain ⟨cTwo, cOne, cThree⟩ := both_counts.{u} policy.numeric
  refine ⟨?_, ?_, ?_⟩
  · show ev policy collection invalid valuation (.eq false (copiesTerm (.numeral 2) both) (.numeral 2)) _ = _
    rw [ev_eq, ev_copies_both, copies_both]
    change policy.booleans.ofProp (Value.integer ((bothGraph policy.numeric).count two) = two) = _
    rw [cTwo]
    exact ofProp_true policy rfl
  · show ev policy collection invalid valuation (.eq false (copiesTerm (.numeral 1) both) (.numeral 1)) _ = _
    rw [ev_eq, ev_copies_both, copies_both]
    change policy.booleans.ofProp (Value.integer ((bothGraph policy.numeric).count one) = one) = _
    rw [cOne]
    exact ofProp_true policy rfl
  · show ev policy collection invalid valuation (.eq false (copiesTerm (.numeral 3) both) (.numeral 0)) _ = _
    rw [ev_eq, ev_copies_both, copies_both]
    change policy.booleans.ofProp (Value.integer ((bothGraph policy.numeric).count three) =
      Value.integer (Int.ofNat 0)) = _
    rw [cThree]
    exact ofProp_true policy rfl

/-- `BagCardinality(SetToBag({1, 2}) (+) SetToBag({2})) = 3`. -/
private theorem parsed_total : eval policy collection invalid valuation total = .boolean true := by
  show ev policy collection invalid valuation (.eq false (cardinalityTerm both) (.numeral 3)) _ = _
  rw [ev_eq]
  change policy.booleans.ofProp (Value.bagCardinality invalid (ev policy collection invalid valuation both _) = _) = _
  rw [ev_both, Value.bagCardinality_function invalid (both_cardinality policy.numeric)]
  exact ofProp_true policy rfl

private theorem parsed_membership :
    eval policy collection invalid valuation member = .boolean true ∧
    eval policy collection invalid valuation nonMember = .boolean true := by
  have dom := ev_domain policy collection invalid valuation (ev_both policy collection invalid valuation
    (fun _ => .set .empty))
  have hd : (bothGraph policy.numeric).domain = (SetData.enum [one, two]).union (SetData.enum [two]) := by
    simp
  refine ⟨?_, ?_⟩
  · show ev policy collection invalid valuation (.mem false (.numeral 2) (.graphDomain rfl both)) _ = _
    rw [ev_mem, dom, hd]
    exact ofProp_true policy (show Value.mem two _ by simp)
  · show ev policy collection invalid valuation (.not (.mem false (.numeral 3) (.graphDomain rfl both))) _ = _
    rw [ev_not, ev_mem, dom, hd]
    rw [show ev policy collection invalid valuation (.numeral 3) (fun _ => .set .empty) = three from rfl]
    have absent : ¬ Value.mem three.{u} (.set ((SetData.enum [one, two]).union (SetData.enum [two]))) := by
      simp [integer_ne]
    simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, Value.isTrue,
      Value.boolean_injective.eq_iff, absent]

/-- `EmptyBag` has cardinality zero and no copies of an absent member. -/
private theorem parsed_empty :
    eval policy collection invalid valuation emptyCount = .boolean true ∧
    eval policy collection invalid valuation emptyCopies = .boolean true := by
  have empty (w : Nat → Value.{u}) : ev policy collection invalid valuation
      (.function rfl ⟨bagsId, [.unit 3, .body]⟩ (.declared ⟨bagsId, [.unit 3, .body, .bound 0, .binder 0]⟩) 0
        (.enum []) (.numeral 1)) w = .function (Graph.setToBag SetData.empty) :=
    ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl
  refine ⟨?_, ?_⟩
  · show ev policy collection invalid valuation (.eq false (cardinalityTerm
      (.function rfl ⟨bagsId, [.unit 3, .body]⟩ (.declared ⟨bagsId, [.unit 3, .body, .bound 0, .binder 0]⟩) 0
        (.enum []) (.numeral 1))) (.numeral 0)) _ = _
    rw [ev_eq]
    change policy.booleans.ofProp (Value.bagCardinality invalid (ev policy collection invalid valuation
      (.function rfl ⟨bagsId, [.unit 3, .body]⟩ (.declared ⟨bagsId, [.unit 3, .body, .bound 0, .binder 0]⟩) 0
        (.enum []) (.numeral 1)) _) = _) = _
    rw [empty, Value.bagCardinality_function invalid Graph.bagCardinality_emptyBag]
    exact ofProp_true policy rfl
  · show ev policy collection invalid valuation (.eq false (copiesTerm (.numeral 1)
      (.function rfl ⟨bagsId, [.unit 3, .body]⟩ (.declared ⟨bagsId, [.unit 3, .body, .bound 0, .binder 0]⟩) 0
        (.enum []) (.numeral 1))) (.numeral 0)) _ = _
    rw [ev_eq, ev_copies policy collection invalid valuation (empty _),
      Graph.copies_of_not_mem (by simp [SetData.empty, SetData.mem, ZFSet.notMem_empty])]
    exact ofProp_true policy rfl

/-- Malformed and out-of-domain operands reach exactly the fixed policies. -/
private theorem parsed_policies :
    eval policy collection invalid valuation nonFunctionCardinality =
      invalid .bagCardinality (.boolean true) ∧
    eval policy collection invalid valuation zeroCardinality =
      invalid .bagCardinality (.function (Graph.ofFn (SetData.enum [one]) fun _ => .integer 0)) ∧
    eval policy collection invalid valuation infiniteCardinality =
      invalid .bagCardinality (.function (Graph.setToBag SetData.naturals)) ∧
    eval policy collection invalid valuation nonFunctionCopies =
      (open Classical in if Value.mem one (policy.numeric .domain [.boolean true])
        then policy.numeric .apply [.boolean true, one] else .integer 0) ∧
    eval policy collection invalid valuation nonSetToBag = collection (.function (.boolean true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Value.bagCardinality invalid (.boolean true) = _
    exact Value.bagCardinality_nonfunction invalid (Value.asFunction_boolean true)
  · show ev policy collection invalid valuation (cardinalityTerm (.function rfl _ _ 0 (.enum [.numeral 1])
      (.numeral 0))) _ = _
    change Value.bagCardinality invalid (ev policy collection invalid valuation (.function rfl _ _ 0
      (.enum [.numeral 1]) (.numeral 0)) _) = _
    rw [ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl]
    refine Value.bagCardinality_undefined invalid (Graph.bagCardinality_of_not_bag fun bag => ?_)
    obtain ⟨n, pos, eq⟩ := bag one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : (0 : Int) = n := Value.integer_injective eq
    omega
  · show ev policy collection invalid valuation (cardinalityTerm (.function rfl _ _ 0
      (.external (.declared ⟨Sequences.naturalsId, [.unit 0]⟩) 0 rfl []) (.numeral 1))) _ = _
    change Value.bagCardinality invalid (ev policy collection invalid valuation (.function rfl _ _ 0
      (.external (.declared ⟨Sequences.naturalsId, [.unit 0]⟩) 0 rfl []) (.numeral 1)) _) = _
    rw [ev_setToBag policy collection invalid valuation (s := SetData.naturals) rfl]
    exact Value.bagCardinality_undefined invalid (Graph.bagCardinality_of_infinite
      (by simpa using SetData.not_finite_naturals))
  · show ev policy collection invalid valuation (copiesTerm (.numeral 1) (.boolean true)) _ = _
    classical
    change (let value := policy.booleans.ofProp (Value.mem one (Value.domain policy.numeric (.boolean true)))
      if policy.booleans.IsBoolean value then
        if policy.booleans.holds value then Value.apply policy.numeric (.boolean true) one
        else Value.integer (Int.ofNat 0)
      else policy.booleans.invalid .conditional
        [value, Value.apply policy.numeric (.boolean true) one, Value.integer (Int.ofNat 0)]) = _
    rw [Value.domain_nonfunction _ (Value.asFunction_boolean true),
      Value.apply_nonfunction _ (Value.asFunction_boolean true)]
    by_cases hm : Value.mem one (policy.numeric .domain [.boolean true]) <;>
      simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, hm, Value.isTrue,
        Value.boolean_injective.eq_iff]
  · change (policy.collectionOperations collection).function (.boolean true) _ = _
    simp [Tagged.Policy.collectionOperations]

private theorem wrong_origins :
    eval policy collection invalid valuation decoyCount = .integer 9 ∧
    eval policy collection invalid valuation decoyCopies = .integer 5 ∧
    eval policy collection invalid valuation decoyIsBag = .integer 11 ∧
    eval policy collection invalid valuation decoyDiff = .integer 12 ∧
    eval policy collection invalid valuation decoySub = .integer 13 ∧
    eval policy collection invalid valuation decoyUnion = .integer 14 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `(-)`, `\sqsubseteq` and `IsABag` -/

private abbrev subId : BindingId := .declared ⟨Sequences.naturalsId, [.unit 2]⟩
private abbrev gtId : BindingId := .declared ⟨Sequences.naturalsId, [.unit 6]⟩
private abbrev leId : BindingId := .declared ⟨Sequences.naturalsId, [.unit 7]⟩
private abbrev natId : BindingId := .declared ⟨Sequences.naturalsId, [.unit 0]⟩

private theorem ofFn_congr {s : SetData.{u}} {f f' : Value.{u} → Value.{u}}
    (he : ∀ x, s.mem x → f x = f' x) : Graph.ofFn s f = Graph.ofFn s f' :=
  Graph.ext_of_domain_lookup (by simp) fun x hx => by
    rw [Graph.domain_ofFn] at hx
    rw [Graph.lookup_ofFn hx, Graph.lookup_ofFn hx, he x hx]

private theorem apply_copies {g : Graph.{u}} {x : Value.{u}} (hx : g.domain.mem x) :
    Value.apply policy.numeric (.function g) x = g.copies x := by
  obtain ⟨y, hy⟩ := Graph.mem_domain.mp hx
  rw [Value.apply_function _ hy, Graph.copies_of_relates hy]

private theorem ev_index {fn key : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.index rfl fn key) w =
      Value.apply policy.numeric (ev policy collection invalid valuation fn w)
        (ev policy collection invalid valuation key w) := rfl

/-- The `LET B == [e \in DOMAIN B1 |-> IF e \in DOMAIN B2 THEN B1[e] - B2[e] ELSE B1[e]]`
of the pinned `(-)` body. The lowering expands each use of `B` with fresh slots. -/
private abbrev diffInner (site : Site) (binder : BindingId) (slot : Nat) (left right : Expr)
    (admitted : signature subId = some 2) : Expr :=
  .function rfl site binder slot (.graphDomain rfl left)
    (.ite (.mem false (.witness slot) (.graphDomain rfl right))
      (.external subId 2 admitted [.index rfl left (.witness slot), .index rfl right (.witness slot)])
      (.index rfl left (.witness slot)))

private theorem ev_diffInner {site : Site} {binder : BindingId} {slot : Nat} {left right : Expr}
    {admitted : signature subId = some 2} {g h : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ∀ w, ev policy collection invalid valuation left w = .function g)
    (hh : ∀ w, ev policy collection invalid valuation right w = .function h) :
    ev policy collection invalid valuation (diffInner site binder slot left right admitted) w =
      .function (Graph.ofFn g.domain (Graph.diffCopies policy.numeric g h)) := by
  classical
  rw [ev_function policy collection invalid valuation (ev_domain policy collection invalid valuation (hg w))]
  congr 1
  refine ofFn_congr fun x hx => ?_
  change (let value := policy.booleans.ofProp (Value.mem (withWitness w slot x slot)
      (ev policy collection invalid valuation (.graphDomain rfl right) (withWitness w slot x)))
    if policy.booleans.IsBoolean value then
      if policy.booleans.holds value then
        Value.sub policy.numeric
          (Value.apply policy.numeric (ev policy collection invalid valuation left (withWitness w slot x))
            (withWitness w slot x slot))
          (Value.apply policy.numeric (ev policy collection invalid valuation right (withWitness w slot x))
            (withWitness w slot x slot))
      else Value.apply policy.numeric (ev policy collection invalid valuation left (withWitness w slot x))
        (withWitness w slot x slot)
    else policy.booleans.invalid .conditional [value, _, _]) = _
  rw [ev_domain policy collection invalid valuation (hh _), hg, hh]
  simp only [withWitness, ite_true, apply_copies policy hx]
  by_cases hm : h.domain.mem x
  · simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, hm, apply_copies policy hm,
      Graph.diffCopies]
  · simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, hm, Graph.diffCopies, Value.isTrue,
      Value.boolean_injective.eq_iff]

/-- The pinned `(-)` body after expanding `LET B` at its three uses. -/
private theorem ev_bagDiff {site : Site} {binder : BindingId} {slot filterSlot : Nat}
    {siteA siteB siteC : Site} {binderA binderB binderC : BindingId} {slotA slotB slotC : Nat}
    {left right : Expr} {admA admB admC : signature subId = some 2} {admGt : signature gtId = some 2}
    {g h : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ∀ w, ev policy collection invalid valuation left w = .function g)
    (hh : ∀ w, ev policy collection invalid valuation right w = .function h) :
    ev policy collection invalid valuation (.function rfl site binder slot
      (.filter filterSlot (.graphDomain rfl (diffInner siteA binderA slotA left right admA))
        (.external gtId 2 admGt
          [.index rfl (diffInner siteB binderB slotB left right admB) (.witness filterSlot), .numeral 0]))
      (.index rfl (diffInner siteC binderC slotC left right admC) (.witness slot))) w =
      .function (Graph.bagDiff policy.numeric g h) := by
  have inner := fun site binder slot adm w =>
    ev_diffInner policy collection invalid valuation (site := site) (binder := binder) (slot := slot)
      (admitted := adm) (w := w) hg hh
  have bound : ev policy collection invalid valuation
      (.filter filterSlot (.graphDomain rfl (diffInner siteA binderA slotA left right admA))
        (.external gtId 2 admGt
          [.index rfl (diffInner siteB binderB slotB left right admB) (.witness filterSlot), .numeral 0])) w =
      .set (g.domain.sep fun x =>
        (Value.lt policy.numeric (.integer 0) (Graph.diffCopies policy.numeric g h x)).isTrue) := by
    change policy.operations.sep (ev policy collection invalid valuation
        (.graphDomain rfl (diffInner siteA binderA slotA left right admA)) w)
      (fun x => Value.isTrue (Value.lt policy.numeric (Value.integer (Int.ofNat 0))
        (Value.apply policy.numeric (ev policy collection invalid valuation
          (diffInner siteB binderB slotB left right admB) (withWitness w filterSlot x))
          (withWitness w filterSlot x filterSlot)))) = _
    rw [ev_domain policy collection invalid valuation (inner _ _ _ _ _)]
    simp only [Tagged.Policy.operations, Value.asSet_set, inner, withWitness, ite_true, Graph.domain_ofFn]
    congr 1
    refine SetData.ext fun x => ?_
    simp only [SetData.mem_sep]
    refine and_congr_right fun hx => ?_
    rw [Value.apply_function _ (Graph.relates_ofFn.mpr ⟨hx, rfl⟩)]
    rfl
  rw [ev_function policy collection invalid valuation bound]
  congr 1
  refine ofFn_congr fun x hx => ?_
  rw [ev_index, inner]
  change Value.apply _ _ (withWitness w slot x slot) = _
  simp only [withWitness, ite_true]
  exact Value.apply_function _ (Graph.relates_ofFn.mpr ⟨(SetData.mem_sep.mp hx).1, rfl⟩)

/-- The pinned `\sqsubseteq` body. -/
private theorem ev_subbag {slot : Nat} {left right : Expr} {admLe : signature leId = some 2}
    {g h : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ∀ w, ev policy collection invalid valuation left w = .function g)
    (hh : ∀ w, ev policy collection invalid valuation right w = .function h) :
    ev policy collection invalid valuation (.junction .conjunction
      [.subsetEq rfl (.graphDomain rfl left) (.graphDomain rfl right),
       .bounded rfl (.quant .forall) [([.name slot], .graphDomain rfl left)]
        (.external leId 2 admLe [.index rfl left (.witness slot), .index rfl right (.witness slot)])]) w =
      policy.booleans.ofProp (Graph.Subbag policy.numeric g h) := by
  classical
  have sub : ev policy collection invalid valuation
      (.subsetEq rfl (.graphDomain rfl left) (.graphDomain rfl right)) w =
      policy.booleans.ofProp (g.domain.subset h.domain) := by
    change (policy.collectionOperations collection).subsetEq
      (ev policy collection invalid valuation (.graphDomain rfl left) w)
      (ev policy collection invalid valuation (.graphDomain rfl right) w) = _
    rw [ev_domain policy collection invalid valuation (hg w), ev_domain policy collection invalid valuation (hh w)]
    by_cases hs : g.domain.subset h.domain <;>
      simp [Tagged.Policy.collectionOperations, Booleans.ofProp, Tagged.Policy.booleans, Value.ofProp, hs]
  have each : ev policy collection invalid valuation
      (.bounded rfl (.quant .forall) [([.name slot], .graphDomain rfl left)]
        (.external leId 2 admLe [.index rfl left (.witness slot), .index rfl right (.witness slot)])) w =
      policy.booleans.ofProp (∀ x, g.domain.mem x →
        (Value.le policy.numeric (g.copies x) (Value.apply policy.numeric (.function h) x)).isTrue) := by
    change policy.booleans.ofProp (Bounded.quantify (policy.collectionOperations collection) .forall
      (fun env => Value.isTrue (Value.le policy.numeric
        (Value.apply policy.numeric (ev policy collection invalid valuation left env) (env slot))
        (Value.apply policy.numeric (ev policy collection invalid valuation right env) (env slot))))
      [(.name slot, ev policy collection invalid valuation (.graphDomain rfl left) w)] w) = _
    rw [ev_domain policy collection invalid valuation (hg w)]
    congr 1
    simp only [Bounded.quantify, BinderPattern.bind, Option.some.injEq, hg, hh]
    refine propext ⟨fun hq x hx => ?_, fun hq x env hx he => ?_⟩
    · have := hq x _ (Value.mem_set.mpr hx) rfl
      simpa [withWitness, apply_copies policy hx] using this
    · subst he
      simpa [withWitness, apply_copies policy (Value.mem_set.mp hx)] using hq x (Value.mem_set.mp hx)
  change (let values := [ev policy collection invalid valuation
      (.subsetEq rfl (.graphDomain rfl left) (.graphDomain rfl right)) w,
      ev policy collection invalid valuation (.bounded rfl (.quant .forall) [([.name slot], .graphDomain rfl left)]
        (.external leId 2 admLe [.index rfl left (.witness slot), .index rfl right (.witness slot)])) w]
    if Value.boolean false ∈ values then Value.boolean false
    else if ∀ value ∈ values, policy.booleans.IsBoolean value then Value.boolean true
    else policy.booleans.invalid (.junction .conjunction) values) = _
  rw [sub, each]
  by_cases hs : g.domain.subset h.domain
  · have same : (∀ x, g.domain.mem x →
        (Value.le policy.numeric (g.copies x) (Value.apply policy.numeric (.function h) x)).isTrue) ↔
        ∀ x, g.domain.mem x → (Value.le policy.numeric (g.copies x) (h.copies x)).isTrue :=
      forall_congr' fun x => imp_congr_right fun hx => by rw [apply_copies policy (hs x hx)]
    rw [propext same]
    by_cases hq : ∀ x, g.domain.mem x → (Value.le policy.numeric (g.copies x) (h.copies x)).isTrue
    · have hsub : Graph.Subbag policy.numeric g h := ⟨hs, hq⟩
      simp only [Booleans.ofProp, ite_eq_left hs, ite_eq_left hq, ite_eq_left hsub]
      simp [Tagged.Policy.booleans, Booleans.IsBoolean, Value.boolean_injective.eq_iff]
    · have hsub : ¬ Graph.Subbag policy.numeric g h := fun e => hq e.2
      simp only [Booleans.ofProp, ite_eq_left hs, ite_eq_right hq, ite_eq_right hsub]
      simp [Tagged.Policy.booleans]
  · have hsub : ¬ Graph.Subbag policy.numeric g h := fun e => hs e.1
    simp only [Booleans.ofProp, ite_eq_right hs, ite_eq_right hsub]
    simp [Tagged.Policy.booleans]

/-- The pinned `IsABag` body on an arbitrary operand. -/
private theorem ev_isABag {site : Site} {slot : Nat} {bag : Expr} {admNat : signature natId = some 0}
    {admGt : signature gtId = some 2} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.mem false bag (.functionSet rfl site (.graphDomain rfl bag)
      (.filter slot (.external natId 0 admNat []) (.external gtId 2 admGt [.witness slot, .numeral 0])))) w =
      policy.booleans.ofProp (Value.mem (ev policy collection invalid valuation bag w)
        ((policy.collectionOperations collection).functionSet
          (Value.domain policy.numeric (ev policy collection invalid valuation bag w))
          (.set (SetData.positiveCounts policy.numeric)))) := by
  change policy.booleans.ofProp (Value.mem (ev policy collection invalid valuation bag w)
    ((policy.collectionOperations collection).functionSet
      (Value.domain policy.numeric (ev policy collection invalid valuation bag w))
      (policy.operations.sep (.set SetData.naturals) fun x =>
        Value.isTrue (Value.lt policy.numeric (Value.integer (Int.ofNat 0)) (withWitness w slot x slot))))) = _
  simp [Tagged.Policy.operations, withWitness, SetData.positiveCounts]

private theorem ev_isABag_function {site : Site} {slot : Nat} {bag : Expr} {admNat : signature natId = some 0}
    {admGt : signature gtId = some 2} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ev policy collection invalid valuation bag w = .function g) :
    ev policy collection invalid valuation (.mem false bag (.functionSet rfl site (.graphDomain rfl bag)
      (.filter slot (.external natId 0 admNat []) (.external gtId 2 admGt [.witness slot, .numeral 0])))) w =
      policy.booleans.ofProp g.IsBag := by
  rw [ev_isABag, hg, Value.domain_function, Graph.isBag_iff_mem_functionSet policy.numeric]
  simp [Tagged.Policy.collectionOperations]

/-! ### The parsed `(-)`, `\sqsubseteq` and `IsABag` fixture -/

private noncomputable abbrev four : Value.{u} := .integer 4

/-- `Left == SetToBag({1, 2, 3}) (+) SetToBag({1, 2})` counts `1` and `2` twice and `3` once. -/
private noncomputable abbrev leftGraph (numeric : Unspecified.{u}) : Graph.{u} :=
  Graph.bagSum numeric (Graph.setToBag (SetData.enum [one, two, three])) (Graph.setToBag (SetData.enum [one, two]))

/-- `Right == SetToBag({1, 3, 4}) (+) SetToBag({3})` counts `3` twice and `1` and `4` once. -/
private noncomputable abbrev rightGraph (numeric : Unspecified.{u}) : Graph.{u} :=
  Graph.bagSum numeric (Graph.setToBag (SetData.enum [one, three, four])) (Graph.setToBag (SetData.enum [three]))

private theorem leftGraph_bag (numeric : Unspecified.{u}) : (leftGraph numeric).IsBag :=
  (Graph.isBag_setToBag _).bagSum numeric (Graph.isBag_setToBag _)

private theorem rightGraph_bag (numeric : Unspecified.{u}) : (rightGraph numeric).IsBag :=
  (Graph.isBag_setToBag _).bagSum numeric (Graph.isBag_setToBag _)

private theorem bothGraph_bag (numeric : Unspecified.{u}) : (bothGraph numeric).IsBag :=
  (Graph.isBag_setToBag _).bagSum numeric (Graph.isBag_setToBag _)

open Classical in
/-- The counts of all three fixture bags at every key. -/
private theorem fixture_counts (numeric : Unspecified.{u}) (x : Value.{u}) :
    (leftGraph numeric).count x =
      (if x = one then 2 else 0) + (if x = two then 2 else 0) + (if x = three then 1 else 0) ∧
    (rightGraph numeric).count x =
      (if x = one then 1 else 0) + (if x = three then 2 else 0) + (if x = four then 1 else 0) ∧
    (bothGraph numeric).count x = (if x = one then 1 else 0) + (if x = two then 2 else 0) := by
  simp only [leftGraph, rightGraph, bothGraph,
    Graph.count_bagSum numeric (Graph.isBag_setToBag _) (Graph.isBag_setToBag _),
    Graph.count_setToBag, SetData.mem_enum, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h1 : x = one
  · subst h1; simp [integer_ne]
  by_cases h2 : x = two
  · subst h2; simp [integer_ne]
  by_cases h3 : x = three
  · subst h3; simp [integer_ne]
  by_cases h4 : x = four
  · subst h4; simp [integer_ne]
  simp [h1, h2, h3, h4]

/-- `Left (-) Right` keeps one copy of `1` (unequal overlap), both copies of
`2` (absent on the right), eliminates `3` (more copies on the right) and has no
`4` (absent on the left). It is the bag `SetToBag({1, 2}) (+) SetToBag({2})`. -/
private theorem diffGraph_eq (numeric numeric' : Unspecified.{u}) :
    Graph.bagDiff numeric (leftGraph numeric') (rightGraph numeric') = bothGraph numeric' := by
  refine ((leftGraph_bag numeric').bagDiff numeric (rightGraph_bag numeric')).ext (bothGraph_bag numeric')
    fun x => ?_
  obtain ⟨l, r, b⟩ := fixture_counts numeric' x
  rw [Graph.count_bagDiff numeric (leftGraph_bag numeric') (rightGraph_bag numeric'), l, r, b]
  by_cases h1 : x = one
  · subst h1; simp [integer_ne]
  by_cases h2 : x = two
  · subst h2; simp [integer_ne]
  by_cases h3 : x = three
  · subst h3; simp [integer_ne]
  simp [h1, h2, h3]

private noncomputable abbrev zeroGraph : Graph.{u} := Graph.ofFn (SetData.enum [one]) fun _ => .integer 0

private noncomputable abbrev emptyGraph : Graph.{u} := Graph.setToBag (SetData.enum [])

private theorem ofProp_false {p : Prop} (h : ¬ p) : policy.booleans.ofProp p = .boolean false := by
  simp [Booleans.ofProp, Tagged.Policy.booleans, h]

private theorem ev_eq_of {left right : Expr} {a b : Value.{u}} {w : Nat → Value.{u}}
    (hl : ev policy collection invalid valuation left w = a)
    (hr : ev policy collection invalid valuation right w = b) :
    ev policy collection invalid valuation (.eq false left right) w = policy.booleans.ofProp (a = b) := by
  rw [ev_eq, hl, hr]

private theorem ev_not_of {arg : Expr} {p : Prop} {w : Nat → Value.{u}}
    (h : ev policy collection invalid valuation arg w = policy.booleans.ofProp p) :
    ev policy collection invalid valuation (.not arg) w = policy.booleans.ofProp (¬ p) := by
  rw [ev_not, h]
  simp [Booleans.isBoolean_ofProp, Booleans.holds_ofProp]

private theorem ev_singletonFn {site : Site} {binder : BindingId} {slot : Nat} {body : Expr} {v : Value.{u}}
    {w : Nat → Value.{u}} (hv : ∀ w, ev policy collection invalid valuation body w = v) :
    ev policy collection invalid valuation (.function rfl site binder slot (.enum [.numeral 1]) body) w =
      .function (Graph.ofFn (SetData.enum [one]) fun _ => v) := by
  rw [ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl]
  simp [hv]

private theorem ev_diff (w : Nat → Value.{u}) :
    ev policy collection invalid valuation diff w = .function (bothGraph policy.numeric) := by
  rw [← diffGraph_eq policy.numeric policy.numeric]
  exact ev_bagDiff policy collection invalid valuation
    (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl))
    (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, three, four]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [three]) rfl))

private theorem both_four (numeric : Unspecified.{u}) : (bothGraph numeric).count four = 0 := by
  rw [(fixture_counts numeric four).2.2]
  simp [integer_ne]

/-- The difference counts `1` once and `2` twice, and has no copies of the
eliminated `3` or the left-absent `4`. -/
private theorem parsed_diff_counts :
    eval policy collection invalid valuation diffOne = .boolean true ∧
    eval policy collection invalid valuation diffTwo = .boolean true ∧
    eval policy collection invalid valuation diffThree = .boolean true ∧
    eval policy collection invalid valuation diffFour = .boolean true := by
  obtain ⟨cTwo, cOne, cThree⟩ := both_counts.{u} policy.numeric
  have cFour := both_four.{u} policy.numeric
  have copies (key : Expr) (n : Nat) (hn : (bothGraph policy.numeric).count
      (ev policy collection invalid valuation key (fun _ => .set .empty)) = n) :
      ev policy collection invalid valuation (.eq false (copiesTerm key diff) (.numeral n)) (fun _ => .set .empty) =
        .boolean true := by
    rw [ev_eq, ev_copies policy collection invalid valuation (ev_diff policy collection invalid valuation _),
      copies_both, hn]
    exact ofProp_true policy rfl
  exact ⟨copies (.numeral 1) 1 cOne, copies (.numeral 2) 2 cTwo, copies (.numeral 3) 0 cThree,
    copies (.numeral 4) 0 cFour⟩

/-- `~BagIn(3, Diff)`, `BagCardinality(Diff) = 3` and `IsABag(Diff)`. -/
private theorem parsed_diff_bag :
    eval policy collection invalid valuation diffThreeOut = .boolean true ∧
    eval policy collection invalid valuation diffTotal = .boolean true ∧
    eval policy collection invalid valuation diffBag = .boolean true := by
  refine ⟨?_, ?_, ?_⟩
  · show ev policy collection invalid valuation (.not (.mem false (.numeral 3) (.graphDomain rfl diff))) _ = _
    rw [ev_not, ev_mem, ev_domain policy collection invalid valuation (ev_diff policy collection invalid valuation _)]
    rw [show ev policy collection invalid valuation (.numeral 3) (fun _ => .set .empty) = three from rfl]
    have absent : ¬ Value.mem three.{u} (.set (bothGraph policy.numeric).domain) := by
      simp [integer_ne]
    rw [Booleans.ofProp, ite_eq_right absent]
    simp [Booleans.IsBoolean, Tagged.Policy.booleans, Value.isTrue, Value.boolean_injective.eq_iff]
  · show ev policy collection invalid valuation (.eq false (cardinalityTerm diff) (.numeral 3)) _ = _
    rw [ev_eq]
    change policy.booleans.ofProp (Value.bagCardinality invalid (ev policy collection invalid valuation diff _) = _) = _
    rw [ev_diff, Value.bagCardinality_function invalid (both_cardinality policy.numeric)]
    exact ofProp_true policy rfl
  · exact (ev_isABag_function policy collection invalid valuation (ev_diff policy collection invalid valuation _)).trans
      (ofProp_true policy (bothGraph_bag _))

/-- `Left (-) Left`, `EmptyBag (-) Right` and `[e \in {1} |-> 0] (-) EmptyBag` all equal `EmptyBag`. -/
private theorem parsed_diff_empty :
    eval policy collection invalid valuation selfDiff = .boolean true ∧
    eval policy collection invalid valuation emptyDiff = .boolean true ∧
    eval policy collection invalid valuation zeroDiff = .boolean true := by
  have empty : ∀ w', ev policy collection invalid valuation
      (.function rfl ⟨bagsId, [.unit 3, .body]⟩ (.declared ⟨bagsId, [.unit 3, .body, .bound 0, .binder 0]⟩) 0
        (.enum []) (.numeral 1)) w' = .function emptyGraph :=
    fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (ev_eq_of policy collection invalid valuation
      (a := .function (Graph.bagDiff policy.numeric (leftGraph policy.numeric) (leftGraph policy.numeric)))
      (b := .function emptyGraph) ?_ (empty _)).trans (ofProp_true policy ?_)
    · exact ev_bagDiff policy collection invalid valuation
        (fun _ => ev_bagSum policy collection invalid valuation
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl))
        (fun _ => ev_bagSum policy collection invalid valuation
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl))
    · rw [Graph.bagDiff_self policy.numeric (leftGraph_bag _)]
      rfl
  · refine (ev_eq_of policy collection invalid valuation
      (a := .function (Graph.bagDiff policy.numeric emptyGraph (rightGraph policy.numeric)))
      (b := .function emptyGraph) ?_ (empty _)).trans (ofProp_true policy ?_)
    · exact ev_bagDiff policy collection invalid valuation empty
        (fun _ => ev_bagSum policy collection invalid valuation
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, three, four]) rfl)
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [three]) rfl))
    · congr 1
      refine ((Graph.isBag_setToBag _).bagDiff policy.numeric (rightGraph_bag _)).ext (Graph.isBag_setToBag _)
        fun x => ?_
      rw [Graph.count_bagDiff policy.numeric (Graph.isBag_setToBag _) (rightGraph_bag _), Graph.count_setToBag]
      simp
  · refine (ev_eq_of policy collection invalid valuation
      (a := .function (Graph.bagDiff policy.numeric zeroGraph emptyGraph))
      (b := .function emptyGraph) ?_ (empty _)).trans (ofProp_true policy ?_)
    · exact ev_bagDiff policy collection invalid valuation
        (fun _ => ev_singletonFn policy collection invalid valuation (v := .integer 0) fun _ => rfl)
        empty
    · congr 1
      refine Graph.ext_of_domain_lookup ?_ fun x hx => ?_
      · refine SetData.ext fun x => ?_
        simp only [Graph.bagDiff, Graph.domain_ofFn, Graph.domain_setToBag, SetData.mem_sep, SetData.mem_enum,
          List.mem_singleton, List.not_mem_nil, iff_false, not_and]
        rintro rfl
        rw [Graph.diffCopies, ite_eq_right (by simp),
          Graph.copies_of_relates (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩), Value.lt_integer]
        exact Int.lt_irrefl 0
      · simp only [Graph.bagDiff, Graph.domain_ofFn, SetData.mem_sep, SetData.mem_enum, List.mem_singleton] at hx
        obtain ⟨rfl, pos⟩ := hx
        rw [Graph.diffCopies, ite_eq_right (by simp),
          Graph.copies_of_relates (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩), Value.lt_integer] at pos
        exact absurd pos (Int.lt_irrefl 0)

/-- The `\sqsubseteq` checks: difference below its left operand, a count-only
failure, a domain-only failure, the empty bag, reflexivity and an infinite right operand. -/
private theorem parsed_subbag :
    eval policy collection invalid valuation diffSub = .boolean true ∧
    eval policy collection invalid valuation countSub = .boolean true ∧
    eval policy collection invalid valuation domainSub = .boolean true ∧
    eval policy collection invalid valuation emptySub = .boolean true ∧
    eval policy collection invalid valuation reflSub = .boolean true ∧
    eval policy collection invalid valuation infiniteSub = .boolean true := by
  have lb := leftGraph_bag.{u} policy.numeric
  have rb := rightGraph_bag.{u} policy.numeric
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ev_subbag policy collection invalid valuation
      (fun _ => ev_bagDiff policy collection invalid valuation (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl)) (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, three, four]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [three]) rfl))) (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl))).trans
      (ofProp_true policy (Graph.subbag_bagDiff _ _ lb rb))
  · refine (ev_not_of policy collection invalid valuation (ev_subbag policy collection invalid valuation (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl))
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl))).trans
      (ofProp_true policy fun sub => ?_)
    have := (Graph.subbag_iff _ lb (Graph.isBag_setToBag _)).mp sub one
    rw [(fixture_counts _ one).1, Graph.count_setToBag] at this
    simp [integer_ne] at this
  · refine (ev_not_of policy collection invalid valuation (ev_subbag policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [four]) rfl) (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl)))).trans
      (ofProp_true policy fun sub => ?_)
    have := (Graph.subbag_iff _ (Graph.isBag_setToBag _) lb).mp sub four
    rw [(fixture_counts _ four).1, Graph.count_setToBag] at this
    simp [integer_ne] at this
  · refine (ev_subbag policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl) (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, three, four]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [three]) rfl))).trans
      (ofProp_true policy ((Graph.subbag_iff _ (Graph.isBag_setToBag _) rb).mpr fun x => ?_))
    rw [Graph.count_setToBag]
    simp
  · exact (ev_subbag policy collection invalid valuation (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, three, four]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [three]) rfl)) (fun _ => ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, three, four]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [three]) rfl))).trans
      (ofProp_true policy ((Graph.subbag_iff _ rb rb).mpr fun _ => Nat.le_refl _))
  · refine (ev_subbag policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.naturals) rfl)).trans
      (ofProp_true policy ((Graph.subbag_iff _ (Graph.isBag_setToBag _) (Graph.isBag_setToBag _)).mpr
        fun x => ?_))
    rw [Graph.count_setToBag, Graph.count_setToBag]
    by_cases hx : x = one
    · subst hx
      simp [SetData.integer_mem_naturals]
    · simp [hx]

/-- `IsABag` holds of two bags and fails for a zero and a Boolean multiplicity. -/
private theorem parsed_isABag :
    eval policy collection invalid valuation leftBag = .boolean true ∧
    eval policy collection invalid valuation emptyIsBag = .boolean true ∧
    eval policy collection invalid valuation zeroNotBag = .boolean true ∧
    eval policy collection invalid valuation booleanNotBag = .boolean true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ev_isABag_function policy collection invalid valuation (ev_bagSum policy collection invalid valuation
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl)
      (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl))).trans
      (ofProp_true policy (leftGraph_bag _))
  · exact (ev_isABag_function policy collection invalid valuation
      (ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl)).trans
      (ofProp_true policy (Graph.isBag_setToBag _))
  · refine (ev_not_of policy collection invalid valuation (ev_isABag_function policy collection invalid valuation
      (ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl))).trans
      (ofProp_true policy fun bag => ?_)
    obtain ⟨n, pos, eq⟩ := bag one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : (0 : Int) = n := Value.integer_injective eq
    omega
  · refine (ev_not_of policy collection invalid valuation (ev_isABag_function policy collection invalid valuation
      (ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl))).trans
      (ofProp_true policy fun bag => ?_)
    obtain ⟨n, -, eq⟩ := bag one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    exact Value.integer_ne_boolean n true eq.symm

/-- `[e \in {1} |-> 0] \sqsubseteq EmptyBag` is FALSE by the pinned body:
the domain is not contained. Pinned TLC returns TRUE because it only compares
positive differences. -/
private theorem parsed_zeroSub : eval policy collection invalid valuation zeroSub = .boolean true :=
  (ev_not_of policy collection invalid valuation (ev_subbag policy collection invalid valuation
    (fun _ => ev_singletonFn policy collection invalid valuation (v := .integer 0) fun _ => rfl)
    (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl))).trans
    (ofProp_true policy fun sub => by simpa using sub.1 one (by simp))

/-- `IsABag(TRUE)` reaches `DOMAIN TRUE` and the collection policy. When the
numeric policy's `DOMAIN TRUE` is a set, it is FALSE, as in pinned TLC. -/
private theorem parsed_nonFunctionIsBag :
    eval policy collection invalid valuation nonFunctionIsBag =
      policy.booleans.ofProp (Value.mem (.boolean true) ((policy.collectionOperations collection).functionSet
        (policy.numeric .domain [.boolean true]) (.set (SetData.positiveCounts policy.numeric)))) ∧
    ∀ s, policy.numeric .domain [.boolean true] = .set s →
      eval policy collection invalid valuation nonFunctionIsBag = .boolean false := by
  have shape : eval policy collection invalid valuation nonFunctionIsBag =
      policy.booleans.ofProp (Value.mem (.boolean true) ((policy.collectionOperations collection).functionSet
        (Value.domain policy.numeric (.boolean true)) (.set (SetData.positiveCounts policy.numeric)))) :=
    ev_isABag policy collection invalid valuation
  rw [Value.domain_nonfunction _ (Value.asFunction_boolean true)] at shape
  refine ⟨shape, fun s hs => shape.trans (ofProp_false policy ?_)⟩
  rw [hs]
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set, Value.mem_set, SetData.mem_functionSet]
  rintro ⟨g, eq, -⟩
  exact Value.function_ne_boolean g true eq


/-! ### The parsed `BagUnion` fixture -/

private theorem bagUnionAdmitted : signature bagUnionId = some 1 := rfl

private theorem ev_bagUnion {family : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.external bagUnionId 1 bagUnionAdmitted [family]) w =
      Value.bagUnion invalid (ev policy collection invalid valuation family w) := rfl

private theorem ev_enum {items : List Expr} {values : List Value.{u}} {w : Nat → Value.{u}}
    (h : List.Forall₂ (fun t v => ev policy collection invalid valuation t w = v) items values) :
    ev policy collection invalid valuation (.enum items) w = .set (SetData.enum values) := by
  change Value.set (SetData.enum (Term.evalList _ _ _ _ items w)) = _
  congr 2
  induction h with
  | nil => rfl
  | cons head _ ih =>
    rw [← head, ← ih]
    rfl

/-- `BagUnion({a, ...})` applied to an enumeration of terms with known values. -/
private theorem ev_bagUnion_enum {items : List Expr} {values : List Value.{u}} {w : Nat → Value.{u}}
    (h : List.Forall₂ (fun t v => ev policy collection invalid valuation t w = v) items values) :
    ev policy collection invalid valuation (.external bagUnionId 1 bagUnionAdmitted [.enum items]) w =
      Value.bagUnion invalid (.set (SetData.enum values)) := by
  rw [ev_bagUnion, ev_enum policy collection invalid valuation h]

/-- `UnionA == SetToBag({1, 2})`. -/
private noncomputable abbrev unionAGraph : Graph.{u} := Graph.setToBag (SetData.enum [one, two])

/-- `UnionB == SetToBag({2, 3}) (+) SetToBag({2})` counts `2` twice and `3` once. -/
private noncomputable abbrev unionBGraph (numeric : Unspecified.{u}) : Graph.{u} :=
  Graph.bagSum numeric (Graph.setToBag (SetData.enum [two, three])) (Graph.setToBag (SetData.enum [two]))

private theorem unionBGraph_bag (numeric : Unspecified.{u}) : (unionBGraph numeric).IsBag :=
  (Graph.isBag_setToBag _).bagSum numeric (Graph.isBag_setToBag _)

open Classical in
private theorem union_counts (numeric : Unspecified.{u}) (x : Value.{u}) :
    unionAGraph.count x = (if x = one then 1 else 0) + (if x = two then 1 else 0) ∧
    (unionBGraph numeric).count x = (if x = two then 2 else 0) + (if x = three then 1 else 0) ∧
    (emptyGraph.{u}).count x = 0 := by
  simp only [unionAGraph, unionBGraph, emptyGraph,
    Graph.count_bagSum numeric (Graph.isBag_setToBag _) (Graph.isBag_setToBag _),
    Graph.count_setToBag, SetData.mem_enum, List.mem_cons, List.not_mem_nil, or_false]
  by_cases h1 : x = one
  · subst h1; simp [integer_ne]
  by_cases h2 : x = two
  · subst h2; simp [integer_ne]
  by_cases h3 : x = three
  · subst h3; simp [integer_ne]
  simp [h1, h2, h3]

private theorem union_distinct (numeric : Unspecified.{u}) :
    unionAGraph.{u} ≠ unionBGraph numeric ∧ unionAGraph.{u} ≠ emptyGraph ∧ unionBGraph numeric ≠ emptyGraph := by
  have c1 := union_counts numeric one
  have c3 := union_counts numeric three
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := congrArg (Graph.count · three) e
    simp only [c3.1, c3.2.1] at this
    simp [integer_ne] at this
  · have := congrArg (Graph.count · one) e
    simp only [c1.1, c1.2.2] at this
    simp [integer_ne] at this
  · have := congrArg (Graph.count · three) e
    simp only [c3.2.1, c3.2.2] at this
    simp [integer_ne] at this

/-- `Union == BagUnion({UnionA, UnionB, EmptyBag})`: three distinct members, one
of them empty, and an overlap at `2`. It equals `UnionA (+) UnionB`. -/
private theorem unionGraph_eq (numeric numeric' : Unspecified.{u}) :
    (SetData.enum [.function unionAGraph, .function (unionBGraph numeric'), .function emptyGraph]).bagUnion =
      Graph.bagSum numeric unionAGraph (unionBGraph numeric') := by
  obtain ⟨ab, ae, be⟩ := union_distinct numeric'
  have split : SetData.enum [.function unionAGraph, .function (unionBGraph numeric'), .function emptyGraph] =
      (SetData.enum [.function unionAGraph]).union
        (SetData.enum [.function (unionBGraph numeric'), .function emptyGraph]) :=
    SetData.ext fun _ => by simp
  have tail := SetData.isFiniteBagFamily_enum (xs := [.function (unionBGraph numeric'), .function emptyGraph.{u}])
    fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      exacts [⟨_, rfl, unionBGraph_bag numeric'⟩, ⟨_, rfl, Graph.isBag_setToBag _⟩]
  have fresh : ¬ (SetData.enum [.function (unionBGraph numeric'), .function emptyGraph.{u}]).mem
      (.function unionAGraph) := by
    simp [Value.function_injective.eq_iff, ab, ae]
  rw [split, SetData.bagUnion_union_singleton numeric' tail (Graph.isBag_setToBag _) fresh,
    SetData.bagUnion_pair numeric' (unionBGraph_bag numeric') (Graph.isBag_setToBag _) be]
  refine ((Graph.isBag_setToBag _).bagSum numeric' ((unionBGraph_bag numeric').bagSum numeric'
    (Graph.isBag_setToBag _))).ext ((Graph.isBag_setToBag _).bagSum numeric (unionBGraph_bag numeric'))
    fun x => ?_
  rw [Graph.count_bagSum numeric' (Graph.isBag_setToBag _) ((unionBGraph_bag numeric').bagSum numeric'
      (Graph.isBag_setToBag _)),
    Graph.count_bagSum numeric' (unionBGraph_bag numeric') (Graph.isBag_setToBag _),
    Graph.count_bagSum numeric (Graph.isBag_setToBag _) (unionBGraph_bag numeric'), (union_counts numeric' x).2.2,
    Nat.add_zero]

private theorem family {xs : List Graph.{u}} (h : ∀ g ∈ xs, g.IsBag) :
    (SetData.enum (xs.map Value.function)).IsFiniteBagFamily :=
  SetData.isFiniteBagFamily_enum fun b hb => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
    exact ⟨g, rfl, h g hg⟩

/-- `BagUnion` of an enumerated finite family of bags with a known union. -/
private theorem ev_bagUnion_family {items : List Expr} {xs : List Graph.{u}} {g : Graph.{u}}
    {w : Nat → Value.{u}}
    (h : List.Forall₂ (fun t v => ev policy collection invalid valuation t w = v) items (xs.map Value.function))
    (bags : ∀ g ∈ xs, g.IsBag) (he : (SetData.enum (xs.map Value.function)).bagUnion = g) :
    ev policy collection invalid valuation (.external bagUnionId 1 bagUnionAdmitted [.enum items]) w =
      .function g := by
  rw [ev_bagUnion_enum policy collection invalid valuation h, Value.bagUnion_family invalid (family bags), he]

private theorem unionSum_bag (numeric : Unspecified.{u}) :
    (Graph.bagSum numeric unionAGraph (unionBGraph numeric)).IsBag :=
  (Graph.isBag_setToBag _).bagSum numeric (unionBGraph_bag numeric)

private theorem ev_union (w : Nat → Value.{u}) :
    ev policy collection invalid valuation union w =
      .function (Graph.bagSum policy.numeric unionAGraph (unionBGraph policy.numeric)) :=
  ev_bagUnion_family policy collection invalid valuation (xs := [unionAGraph, unionBGraph policy.numeric, emptyGraph])
    (.cons (ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl)
      (.cons (ev_bagSum policy collection invalid valuation
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two, three]) rfl)
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two]) rfl))
        (.cons (ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl) .nil)))
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      exacts [Graph.isBag_setToBag _, unionBGraph_bag _, Graph.isBag_setToBag _])
    (unionGraph_eq policy.numeric policy.numeric)

private theorem union_copies {key n : Nat}
    (hn : unionAGraph.{u}.count (Value.integer (Int.ofNat key)) +
      (unionBGraph policy.numeric).count (Value.integer (Int.ofNat key)) = n) :
    eval policy collection invalid valuation (.eq false (copiesTerm (.numeral key) union) (.numeral n)) =
      .boolean true := by
  show ev policy collection invalid valuation _ _ = _
  rw [ev_eq, ev_copies policy collection invalid valuation (ev_union policy collection invalid valuation _),
    (unionSum_bag policy.numeric).copies,
    Graph.count_bagSum policy.numeric (Graph.isBag_setToBag _) (unionBGraph_bag _)]
  rw [show ev policy collection invalid valuation (.numeral key) (fun _ => .set .empty) =
    Value.integer (Int.ofNat key) from rfl]
  exact ofProp_true policy (congrArg (fun m : Nat => Value.integer (m : Int)) hn)

/-- `Union` counts `1` once (only in `UnionA`), `2` three times (the overlap
adds), `3` once and `4` not at all (absent from every member). -/
private theorem parsed_union_counts :
    eval policy collection invalid valuation unionOne = .boolean true ∧
    eval policy collection invalid valuation unionTwo = .boolean true ∧
    eval policy collection invalid valuation unionThree = .boolean true ∧
    eval policy collection invalid valuation unionAbsent = .boolean true := by
  refine ⟨union_copies policy collection invalid valuation ?_, union_copies policy collection invalid valuation ?_,
    union_copies policy collection invalid valuation ?_, ?_⟩
  · obtain ⟨a, b, -⟩ := union_counts policy.numeric (Value.integer (Int.ofNat 1))
    rw [a, b]; simp [integer_ne]
  · obtain ⟨a, b, -⟩ := union_counts policy.numeric (Value.integer (Int.ofNat 2))
    rw [a, b]; simp [integer_ne]
  · obtain ⟨a, b, -⟩ := union_counts policy.numeric (Value.integer (Int.ofNat 3))
    rw [a, b]; simp [integer_ne]
  · show ev policy collection invalid valuation (.not (.mem false (.numeral 4) (.graphDomain rfl union))) _ = _
    rw [ev_not, ev_mem, ev_domain policy collection invalid valuation (ev_union policy collection invalid valuation _)]
    rw [show ev policy collection invalid valuation (.numeral 4) (fun _ => .set .empty) = four from rfl]
    have hd : (Graph.bagSum policy.numeric unionAGraph (unionBGraph policy.numeric)).domain =
        (SetData.enum [one, two]).union ((SetData.enum [two, three]).union (SetData.enum [two])) := by
      simp
    rw [hd]
    have absent : ¬ Value.mem four.{u}
        (.set ((SetData.enum [one, two]).union ((SetData.enum [two, three]).union (SetData.enum [two])))) := by
      simp [integer_ne]
    simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, Value.isTrue,
      Value.boolean_injective.eq_iff, absent]

/-- `BagCardinality(Union) = 5`, `IsABag(Union)` and `Union = UnionA (+) UnionB`. -/
private theorem parsed_union_bag :
    eval policy collection invalid valuation unionTotal = .boolean true ∧
    eval policy collection invalid valuation unionIsBag = .boolean true ∧
    eval policy collection invalid valuation unionSum = .boolean true := by
  refine ⟨?_, ?_, ?_⟩
  · show ev policy collection invalid valuation (.eq false (cardinalityTerm union) (.numeral 5)) _ = _
    rw [ev_eq]
    change policy.booleans.ofProp (Value.bagCardinality invalid (ev policy collection invalid valuation union _) = _) = _
    have pairA : unionAGraph.{u}.bagCardinality = some 2 := by
      rw [Graph.bagCardinality_setToBag (SetData.finite_enum _), SetData.cardinality_enum]
      simp [List.toFinset_cons, Finset.card_insert_of_notMem, integer_ne]
    have pairB : (Graph.setToBag (SetData.enum [two.{u}, three])).bagCardinality = some 2 := by
      rw [Graph.bagCardinality_setToBag (SetData.finite_enum _), SetData.cardinality_enum]
      simp [List.toFinset_cons, Finset.card_insert_of_notMem, integer_ne]
    have single : (Graph.setToBag (SetData.enum [two.{u}])).bagCardinality = some 1 := by
      rw [Graph.bagCardinality_setToBag (SetData.finite_enum _), SetData.cardinality_enum]
      simp
    rw [ev_union, Value.bagCardinality_function invalid (Graph.bagCardinality_bagSum policy.numeric pairA
      (Graph.bagCardinality_bagSum policy.numeric pairB single))]
    exact ofProp_true policy rfl
  · exact (ev_isABag_function policy collection invalid valuation (ev_union policy collection invalid valuation _)).trans
      (ofProp_true policy (unionSum_bag _))
  · exact (ev_eq_of policy collection invalid valuation (ev_union policy collection invalid valuation _)
      (ev_bagSum policy collection invalid valuation
        (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl)
        (fun _ => ev_bagSum policy collection invalid valuation
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two, three]) rfl)
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two]) rfl)))).trans
      (ofProp_true policy rfl)

private theorem ev_ne_of {left right : Expr} {a b : Value.{u}} {w : Nat → Value.{u}}
    (hl : ev policy collection invalid valuation left w = a)
    (hr : ev policy collection invalid valuation right w = b) :
    ev policy collection invalid valuation (.eq true left right) w = policy.booleans.ofProp (a ≠ b) := by
  change policy.booleans.ofProp (¬ (ev policy collection invalid valuation left w =
    ev policy collection invalid valuation right w)) = _
  rw [hl, hr]

private theorem ev_unionA (w : Nat → Value.{u}) {site : Site} {binder : BindingId} {slot : Nat} :
    ev policy collection invalid valuation (.function rfl site binder slot (.enum [.numeral 1, .numeral 2])
      (.numeral 1)) w = .function unionAGraph :=
  ev_setToBag policy collection invalid valuation (s := SetData.enum [one, two]) rfl

/-- A set has no repeated members: `BagUnion({UnionA, UnionA})` is `UnionA`, not
`UnionA (+) UnionA`. -/
private theorem parsed_union_duplicates :
    eval policy collection invalid valuation duplicateUnion = .boolean true ∧
    eval policy collection invalid valuation duplicateNotSum = .boolean true := by
  have pair (w : Nat → Value.{u}) {site site' : Site} {binder binder' : BindingId} {slot slot' : Nat} :
      ev policy collection invalid valuation (.external bagUnionId 1 bagUnionAdmitted [.enum
        [.function rfl site binder slot (.enum [.numeral 1, .numeral 2]) (.numeral 1),
         .function rfl site' binder' slot' (.enum [.numeral 1, .numeral 2]) (.numeral 1)]]) w =
        .function unionAGraph :=
    ev_bagUnion_family policy collection invalid valuation (xs := [unionAGraph, unionAGraph])
      (.cons (ev_unionA policy collection invalid valuation w)
        (.cons (ev_unionA policy collection invalid valuation w) .nil))
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
        exact hg ▸ Graph.isBag_setToBag _)
      (SetData.bagUnion_pair_self (Graph.isBag_setToBag _))
  refine ⟨(ev_eq_of policy collection invalid valuation (pair _) (ev_unionA policy collection invalid valuation _)).trans
    (ofProp_true policy rfl), (ev_ne_of policy collection invalid valuation (pair _)
      (ev_bagSum policy collection invalid valuation (fun _ => ev_unionA policy collection invalid valuation _)
        (fun _ => ev_unionA policy collection invalid valuation _))).trans (ofProp_true policy fun e => ?_)⟩
  have := congrArg (Graph.count · one) (Value.function_injective e)
  simp only [Graph.count_bagSum policy.numeric (Graph.isBag_setToBag _) (Graph.isBag_setToBag _),
    (union_counts policy.numeric one).1] at this
  simp [integer_ne] at this

/-- `BagUnion({}) = EmptyBag`, `BagUnion({EmptyBag}) = EmptyBag` and
`BagUnion({UnionB}) = UnionB`. -/
private theorem parsed_union_small :
    eval policy collection invalid valuation emptyUnion = .boolean true ∧
    eval policy collection invalid valuation emptyMemberUnion = .boolean true ∧
    eval policy collection invalid valuation singleUnion = .boolean true := by
  have emptyBag (w : Nat → Value.{u}) {site : Site} {binder : BindingId} {slot : Nat} :
      ev policy collection invalid valuation (.function rfl site binder slot (.enum []) (.numeral 1)) w =
        .function emptyGraph :=
    ev_setToBag policy collection invalid valuation (s := SetData.enum []) rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (ev_eq_of policy collection invalid valuation
      (ev_bagUnion_family policy collection invalid valuation (xs := []) .nil (by simp) SetData.bagUnion_empty)
      (emptyBag _)).trans (ofProp_true policy rfl)
  · exact (ev_eq_of policy collection invalid valuation
      (ev_bagUnion_family policy collection invalid valuation (xs := [emptyGraph]) (.cons (emptyBag _) .nil)
        (by simp [Graph.isBag_setToBag]) (SetData.bagUnion_singleton (Graph.isBag_setToBag _)))
      (emptyBag _)).trans (ofProp_true policy rfl)
  · exact (ev_eq_of policy collection invalid valuation
      (ev_bagUnion_family policy collection invalid valuation (xs := [unionBGraph policy.numeric])
        (.cons (ev_bagSum policy collection invalid valuation
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two, three]) rfl)
          (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two]) rfl)) .nil)
        (by simp [unionBGraph_bag]) (SetData.bagUnion_singleton (unionBGraph_bag _)))
      (ev_bagSum policy collection invalid valuation
        (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two, three]) rfl)
        (fun _ => ev_setToBag policy collection invalid valuation (s := SetData.enum [two]) rfl))).trans
      (ofProp_true policy rfl)

/-- A finite family may contain a bag with an infinite domain:
`CopiesIn(1, BagUnion({SetToBag(Nat), UnionA})) = 2`. -/
private theorem parsed_union_infiniteMember :
    eval policy collection invalid valuation infiniteMemberUnion = .boolean true := by
  have natCount (n : Nat) : (Graph.setToBag SetData.naturals.{u}).count (Value.integer n) = 1 := by
    rw [Graph.count_setToBag]
    simp [SetData.mem_naturals]
  have ne : Graph.setToBag SetData.naturals.{u} ≠ unionAGraph := fun e => by
    have := congrArg (Graph.count · (Value.integer (0 : Nat))) e
    simp only [natCount, (union_counts policy.numeric (Value.integer (0 : Nat))).1] at this
    simp [integer_ne] at this
  refine (ev_eq_of policy collection invalid valuation (ev_copies policy collection invalid valuation
    (ev_bagUnion_family policy collection invalid valuation
      (xs := [Graph.setToBag SetData.naturals, unionAGraph])
      (.cons (ev_setToBag policy collection invalid valuation (s := SetData.naturals) rfl)
        (.cons (ev_unionA policy collection invalid valuation _) .nil))
      (by simp [Graph.isBag_setToBag])
      (SetData.bagUnion_pair policy.numeric (Graph.isBag_setToBag _) (Graph.isBag_setToBag _) ne))) rfl).trans
    (ofProp_true policy ?_)
  rw [((Graph.isBag_setToBag _).bagSum policy.numeric (Graph.isBag_setToBag _)).copies,
    Graph.count_bagSum policy.numeric (Graph.isBag_setToBag _) (Graph.isBag_setToBag _)]
  change Value.integer (((Graph.setToBag SetData.naturals).count (Value.integer (1 : Nat)) +
    unionAGraph.count (Value.integer (1 : Nat)) : Nat) : Int) = Value.integer (Int.ofNat 2)
  rw [natCount, (union_counts policy.numeric _).1]
  simp [integer_ne]

private theorem ev_image_setToBag {slot slot' : Nat} {site : Site} {binder : BindingId} {bound : Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation
      (.image slot bound (.function rfl site binder slot' (.enum [.witness slot]) (.numeral 1))) w =
      .set (s.image fun n => .function (Graph.setToBag (SetData.enum [n]))) := by
  change policy.operations.image (ev policy collection invalid valuation bound w)
    (fun x => ev policy collection invalid valuation
      (.function rfl site binder slot' (.enum [.witness slot]) (.numeral 1)) (withWitness w slot x)) = _
  rw [hb]
  have image (f : Value.{u} → Value.{u}) : policy.operations.image (.set s) f = .set (s.image f) := by
    simp [Tagged.Policy.operations]
  rw [image]
  congr 2
  funext x
  exact ev_setToBag policy collection invalid valuation
    (ev_enum policy collection invalid valuation (values := [x]) (.cons (show withWitness w slot x slot = x by
      simp [withWitness]) .nil))

/-- `{SetToBag({n}) : n \in Nat}` is an infinite family of bags. -/
private theorem infiniteFamily_not_finite :
    ¬ (SetData.naturals.{u}.image fun n => .function (Graph.setToBag (SetData.enum [n]))).Finite := by
  intro fin
  apply SetData.not_finite_naturals
  have injective : Function.Injective fun n : Value.{u} => Value.function (Graph.setToBag (SetData.enum [n])) := by
    intro a b e
    have := congrArg Graph.domain (Value.function_injective e)
    simp only [Graph.domain_setToBag] at this
    have m : (SetData.enum [a]).mem a := by simp
    rw [this] at m
    simpa using m
  have image : (SetData.naturals.image fun n => .function (Graph.setToBag (SetData.enum [n]))).elements =
      (fun n : Value.{u} => Value.function (Graph.setToBag (SetData.enum [n]))) '' SetData.naturals.elements := by
    ext v
    exact SetData.mem_image
  exact Set.Finite.of_finite_image (image ▸ fin) injective.injOn

/-- Non-sets, families with a non-bag member and infinite families reach the
fixed `BagUnion` policy on the original operand. -/
private theorem parsed_union_policies :
    eval policy collection invalid valuation nonSetUnion = invalid .bagUnion (.boolean true) ∧
    eval policy collection invalid valuation zeroMemberUnion =
      invalid .bagUnion (.set (SetData.enum [.function zeroGraph, .function unionAGraph])) ∧
    eval policy collection invalid valuation nonFunctionUnion =
      invalid .bagUnion (.set (SetData.enum [.boolean true])) ∧
    eval policy collection invalid valuation infiniteUnion =
      invalid .bagUnion (.set (SetData.naturals.image fun n => .function (Graph.setToBag (SetData.enum [n])))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Value.bagUnion_nonset invalid (Value.asSet_boolean true)
  · refine (ev_bagUnion_enum policy collection invalid valuation
      (.cons (ev_singletonFn policy collection invalid valuation (v := .integer 0) fun _ => rfl)
        (.cons (ev_unionA policy collection invalid valuation _) .nil))).trans
      (Value.bagUnion_undefined invalid fun hs => ?_)
    obtain ⟨g, e, bag⟩ := hs.2 (.function zeroGraph) (by simp)
    cases Value.function_injective e
    obtain ⟨n, pos, eq⟩ := bag one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : (0 : Int) = n := Value.integer_injective eq
    omega
  · refine (ev_bagUnion_enum policy collection invalid valuation (values := [.boolean true]) (.cons rfl .nil)).trans
      (Value.bagUnion_undefined invalid fun hs => ?_)
    obtain ⟨g, e, -⟩ := hs.2 (.boolean true) (by simp)
    exact Value.function_ne_boolean g true e.symm
  · exact (ev_bagUnion policy collection invalid valuation).trans
      ((congrArg (Value.bagUnion invalid) (ev_image_setToBag policy collection invalid valuation
        (s := SetData.naturals) rfl)).trans
      (Value.bagUnion_undefined invalid fun hs => infiniteFamily_not_finite hs.1))

open Lean in
run_cmd do
  let declarations := [``both_counts, ``both_cardinality, ``parsed_counts, ``parsed_total,
    ``parsed_membership, ``parsed_empty, ``parsed_policies, ``wrong_origins,
    ``Graph.copies_of_relates, ``Graph.copies_of_not_mem, ``Graph.count_of_not_mem, ``Graph.IsBag.copies,
    ``Graph.IsBag.count_pos, ``Graph.domain_setToBag, ``Graph.isBag_setToBag, ``Graph.count_setToBag,
    ``Graph.domain_bagSum, ``Graph.IsBag.bagSum, ``Graph.count_bagSum, ``Graph.bagCardinality_of_bag,
    ``Graph.bagCardinality_of_infinite, ``Graph.bagCardinality_of_not_bag, ``Graph.bagCardinality_setToBag,
    ``Graph.bagCardinality_emptyBag, ``Graph.bagCardinality_bagSum, ``Graph.partialCount_reference,
    ``Graph.partialCount_unique, ``Value.bagCardinality_function, ``Value.bagCardinality_undefined,
    ``Value.bagCardinality_nonfunction, ``diffGraph_eq, ``parsed_diff_counts, ``parsed_diff_bag,
    ``parsed_diff_empty, ``parsed_subbag, ``parsed_isABag, ``parsed_zeroSub, ``parsed_nonFunctionIsBag,
    ``Graph.IsBag.count_pos_iff, ``Graph.IsBag.ext, ``SetData.mem_positiveCounts,
    ``Graph.isBag_iff_mem_functionSet, ``Graph.domain_bagDiff_subset, ``Graph.mem_domain_bagDiff,
    ``Graph.count_bagDiff, ``Graph.IsBag.bagDiff, ``Graph.not_mem_bagDiff_of_le,
    ``Graph.count_bagDiff_of_not_mem, ``Graph.bagDiff_bagSum, ``Graph.bagDiff_self, ``Graph.subbag_iff,
    ``Graph.subbag_bagDiff, ``Graph.subbag_bagSum, ``Graph.Subbag.antisymm,
    ``Graph.partialCount_value_reference, ``Graph.partialCount_value_unique, ``SetData.mem_bagSupport,
    ``SetData.domain_bagUnion, ``SetData.count_bagUnion_of_not_mem, ``SetData.count_bagUnion,
    ``SetData.IsFiniteBagFamily.isBag_bagUnion, ``SetData.isFiniteBagFamily_enum, ``SetData.bagUnion_empty,
    ``SetData.bagUnion_singleton, ``SetData.bagUnion_pair_self, ``SetData.bagUnion_pair,
    ``SetData.bagUnion_union_singleton, ``SetData.copies_copiesFamily, ``SetData.memberCopies_function,
    ``SetData.bagUnion_reference, ``SetData.bagUnion_reference_unique, ``Value.bagUnion_family,
    ``Value.bagUnion_undefined, ``Value.bagUnion_nonset, ``unionGraph_eq, ``infiniteFamily_not_finite,
    ``parsed_union_counts, ``parsed_union_bag, ``parsed_union_duplicates, ``parsed_union_small,
    ``parsed_union_infiniteMember, ``parsed_union_policies]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Bags source equations, reusable laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.BagsSource
