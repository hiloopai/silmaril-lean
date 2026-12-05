module

import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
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
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← parse (include_str "Fixtures/BagsSource.tla"))
  quoteTerm (← lower checked name)

private def decoyId : ModuleId := "fixture/decoy/Bags"

private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse ("---- MODULE Bags ----\nSetToBag(S) == 7\nB1 (+) B2 == 4\n" ++
    "CopiesIn(e, B) == 5\nBagCardinality(B) == 9\n====")
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Bags\n" ++
    "OtherCount == BagCardinality(SetToBag({}))\nOtherCopies == CopiesIn(2, SetToBag({2}) (+) SetToBag({2}))\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Bags", decoyId)]
  let uses := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  for unit in [0, 1, 2, 3] do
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
  let union ← parse "---- MODULE Union ----\nEXTENDS Bags\nOut == BagUnion({EmptyBag})\n===="
  let unionChecked ← resolveFixture union
  let unionResult := unionChecked.lowerState 48 (.declared ⟨root, [.unit 0]⟩)
  let .error (.lowering ⟨_, .unsupported .letDeclaration⟩) := unionResult
    | throwError "LOCAL Sum acquired a denotation: {reprStr (unionResult.map (·.term))}"
  logInfo "Pinned Bags IDs, body expansion, wrong-origin signatures and unsupported Sum controls passed"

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
    eval policy collection invalid valuation decoyCopies = .integer 5 := ⟨rfl, rfl⟩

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
    ``Value.bagCardinality_nonfunction]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Bags source equations, reusable laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.BagsSource
