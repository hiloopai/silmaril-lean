module

import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! `SubBag` uses from the parsed `Fixtures/SubBagSource.tla`, lowered by the
Bags profile with `SubBag` bound to its pinned declaration, unit 11. Their
values are proved over arbitrary fixed policies and valuations. The meta checks
bind the call to the pinned identity and body, show that a mutated body fails
the body gate, and cover shadowing and foreign `SubBag` declarations. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.SubBagSource

open Resolution Data.Tagged Bags

private abbrev Expr := Term signature .collections
private meta abbrev root : ModuleId := "fixture/SubBagSource"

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

private def fixture : TermElabM Surface.Module := parse (include_str "Fixtures/SubBagSource.tla")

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
  | .mem negated element set =>
    return node ``Term.mem #[toExpr negated, ← quoteTerm element, ← quoteTerm set]
  | .enum args => return node ``Term.enum #[← terms args]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .external id arity _ args =>
    let proof ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[toExpr id, toExpr arity, proof, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  quoteTerm (← lower (← resolveFixture (← fixture)) name)

/-- The pinned `SubBag` definition, unit 11 of `Bags.tla`, without its comments. -/
private def transcription (combineRange body : String) : String :=
  "---- MODULE Bags ----\nSubBag(B) ==\n" ++
  "  LET RemoveFromDom(x, f) == [y \\in (DOMAIN f) \\ {x} |-> f[y]]\n" ++
  "      Combine(x, BagSet) == \n" ++
  "         BagSet \\cup\n" ++
  "          {[y \\in (DOMAIN f) \\cup {x} |-> IF y = x THEN i ELSE f[y]] :\n" ++
  "                f \\in BagSet, i \\in " ++ combineRange ++ "}\n" ++
  "      Biggest == LET Range == {B[x] : x \\in DOMAIN B}\n" ++
  "                 IN  IF Range = {} THEN 0\n" ++
  "                                   ELSE CHOOSE r \\in Range :\n" ++
  "                                           \\A s \\in Range : r \\geq s\n" ++
  "      RSB[BB \\in UNION {[S -> 1..Biggest] : S \\in SUBSET DOMAIN B}] ==\n" ++
  "        IF BB = << >> THEN " ++ body ++ "\n" ++
  "                      ELSE LET x == CHOOSE x \\in DOMAIN BB : TRUE\n" ++
  "                           IN  Combine(x, RSB[RemoveFromDom(x, BB)])\n" ++
  "  IN RSB[B]\n===="

private def decoyId : ModuleId := "fixture/decoy/Bags"

-- Pinned identity and body, body mutations, shadowing and foreign declarations.
run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let checked ← resolveFixture (← fixture)
  let some bags := checked.registry.moduleAt bagsId | throwError "missing pinned Bags"
  let some sub := bags.exports.find? (·.id == subBagId) | throwError "missing SubBag"
  unless sub.name == .ident "SubBag" && sub.kind == .operator && sub.slots == [.expression] do
    throwError "unexpected SubBag declaration"
  -- `Graph.subBags`, `Graph.combine`, `Graph.removeFromDom`, `Graph.biggest`,
  -- `Graph.rsbDomain` and `Graph.SolvesSubBagRecursion` state this body. A
  -- changed body fails here even under the same ID.
  let transcribed ← parse (transcription "1..B[x]" "{<< >>}")
  unless reprStr [pinned.bags.units[11]?] == reprStr (transcribed.units.map some) do
    throwError "pinned SubBag body differs from the transcribed contract"
  -- The comparison is sensitive to the body: two one-token mutations differ.
  for (range, body) in [("0..B[x]", "{<< >>}"), ("1..B[x]", "{}")] do
    let mutated ← parse (transcription range body)
    if reprStr [pinned.bags.units[11]?] == reprStr (mutated.units.map some) then
      throwError "a mutated SubBag body passed the body gate"
  -- Each use lowers to the pinned ID, not to the root's same-named LET names.
  for name in ["Subs", "EmptySubs", "SingleSubs", "NonFunction", "ZeroBag", "BooleanBag", "InfiniteBag"] do
    let .external id 1 _ [_] ← lower checked name | throwError "{name}: unexpected SubBag term"
    unless id == subBagId do throwError "{name}: unexpected SubBag identity"
  for name in ["HasEmpty", "HasSelf", "HasPart", "TooMany", "AbsentKey", "ZeroMember"] do
    let .mem false _ (.external id 1 _ [_]) ← lower checked name
      | throwError "{name}: unexpected membership term"
    unless id == subBagId do throwError "{name}: unexpected SubBag identity"
  let rootRefs := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  for name in ["x", "BB", "RSB", "Combine", "Biggest", "RemoveFromDom"] do
    let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
      | throwError "missing shadowing definition {name}"
    if rootRefs.contains binding.id then throwError "a SubBag use reached the root's {name}"
  unless rootRefs.contains subBagId do throwError "the root does not reference the pinned SubBag"
  -- A module named Bags under another identity keeps its own SubBag body.
  let decoy ← parse "---- MODULE Bags ----\nSubBag(B) == 15\n===="
  let source ← parse "---- MODULE Decoy ----\nEXTENDS Bags\nOut == SubBag(TRUE)\n===="
  let decoyChecked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Bags", decoyId)]
  let .numeral 15 ← lower decoyChecked "Out" | throwError "a decoy SubBag acquired the pinned denotation"
  -- A root declaration named SubBag keeps its own body.
  let own ← parse ("---- MODULE Own ----\nEXTENDS Naturals\nSubBag(B) == B\n" ++
    "Out == SubBag(16)\n====")
  let .numeral 16 ← lower (← resolveFixture own [] [("Naturals", Sequences.naturalsId)]) "Out"
    | throwError "a root SubBag acquired the pinned denotation"
  -- A signature-only Bags supplies no admitted SubBag.
  let foreign ← parse "---- MODULE Foreign ----\nEXTENDS Bags\nOut == SubBag(TRUE)\n===="
  let other ← resolveFixture foreign
    [(decoyId, .signature "Bags" [] [.operator (.ident "SubBag") [.expression]])] [("Bags", decoyId)]
  let .error (.levels ⟨_, .missingExternalSignature rejected⟩) := other.lowerState 48 (.declared ⟨root, [.unit 0]⟩)
    | throwError "a foreign SubBag signature was admitted"
  unless rejected == .declared ⟨decoyId, [.member 0]⟩ do throwError "unexpected rejected signature ID"
  logInfo "Pinned SubBag identity and body, mutation, shadowing and foreign-declaration controls passed"

end

private def subs : Expr := by_elab emit "Subs"
private def emptySubs : Expr := by_elab emit "EmptySubs"
private def singleSubs : Expr := by_elab emit "SingleSubs"
private def hasEmpty : Expr := by_elab emit "HasEmpty"
private def hasSelf : Expr := by_elab emit "HasSelf"
private def hasPart : Expr := by_elab emit "HasPart"
private def tooMany : Expr := by_elab emit "TooMany"
private def absentKey : Expr := by_elab emit "AbsentKey"
private def zeroMember : Expr := by_elab emit "ZeroMember"
private def nonFunction : Expr := by_elab emit "NonFunction"
private def zeroBag : Expr := by_elab emit "ZeroBag"
private def booleanBag : Expr := by_elab emit "BooleanBag"
private def infiniteBag : Expr := by_elab emit "InfiniteBag"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

private noncomputable abbrev ev (term : Expr) (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy invalid) valuation w

private noncomputable def eval (term : Expr) : Value.{u} :=
  ev policy collection invalid valuation term (fun _ => .set .empty)

private theorem ev_function {site : Site} {binder : BindingId} {slot : Nat} {bound body : Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation (.function rfl site binder slot bound body) w =
      .function (Graph.ofFn s fun x => ev policy collection invalid valuation body (withWitness w slot x)) := by
  change (policy.collectionOperations collection).function (ev policy collection invalid valuation bound w)
    (fun x => ev policy collection invalid valuation body (withWitness w slot x)) = _
  rw [hb]
  simp [Tagged.Policy.collectionOperations]

/-- `[n \in S |-> c]` for a numeral `c`. -/
private theorem ev_const {site : Site} {binder : BindingId} {slot c : Nat} {bound : Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection invalid valuation bound w = .set s) :
    ev policy collection invalid valuation (.function rfl site binder slot bound (.numeral c)) w =
      .function (Graph.ofFn s fun _ => .integer c) :=
  ev_function policy collection invalid valuation hb

private noncomputable abbrev one : Value.{u} := .integer 1
private noncomputable abbrev two : Value.{u} := .integer 2
private noncomputable abbrev three : Value.{u} := .integer 3

/-- `B == [n \in {1, 2, 3} |-> n]`: one copy of `1`, two of `2` and three of `3`. -/
private noncomputable abbrev bGraph : Graph.{u} := Graph.ofFn (SetData.enum [one, two, three]) fun x => x

private theorem ev_b {site : Site} {binder : BindingId} {slot : Nat} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.function rfl site binder slot
      (.enum [.numeral 1, .numeral 2, .numeral 3]) (.witness slot)) w = .function bGraph := by
  rw [ev_function policy collection invalid valuation (s := SetData.enum [one, two, three]) rfl]
  congr 2
  funext x
  show withWitness w slot x slot = x
  simp [withWitness]

/-- `SubBag(X)` is the `Value.subBag` interpretation of the operand. -/
private theorem ev_subBag {operand : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.external subBagId 1 rfl [operand]) w =
      Value.subBag invalid (ev policy collection invalid valuation operand w) := rfl

private theorem ev_mem {element set : Expr} {w : Nat → Value.{u}} :
    ev policy collection invalid valuation (.mem false element set) w =
      policy.booleans.ofProp (Value.mem (ev policy collection invalid valuation element w)
        (ev policy collection invalid valuation set w)) := rfl

private theorem ofProp_true {p : Prop} (h : p) : policy.booleans.ofProp p = .boolean true := by
  simp [Booleans.ofProp, Tagged.Policy.booleans, h]

private theorem ofProp_false {p : Prop} (h : ¬ p) : policy.booleans.ofProp p = .boolean false := by
  simp [Booleans.ofProp, Tagged.Policy.booleans, h]

private theorem integer_ne {a b : Int} (h : a ≠ b) : Value.integer.{u} a ≠ Value.integer b :=
  fun e => h (Value.integer_injective e)

private theorem keys_nodup : [one.{u}, two, three].Nodup := by
  simp [integer_ne]

open Classical in
/-- A constant positive count on listed keys. -/
private theorem count_const (xs : List Value.{u}) (c : Int) (y : Value.{u}) :
    (Graph.ofFn (SetData.enum xs) fun _ => .integer c).count y = if y ∈ xs then c.toNat else 0 := by
  by_cases hy : y ∈ xs
  · simp [Graph.count, Graph.copies, Graph.lookup_ofFn (show (SetData.enum xs).mem y by simpa using hy), hy,
      Value.asInt_integer]
  · rw [Graph.count_of_not_mem (by simpa using hy), ite_eq_right hy]

private theorem const_bag (xs : List Value.{u}) {c : Int} (hc : 0 < c) :
    (Graph.ofFn (SetData.enum xs) fun _ => .integer c).IsBag := by
  intro x y hr
  obtain ⟨-, rfl⟩ := Graph.relates_ofFn.mp hr
  exact ⟨c.toNat, by omega, congrArg Value.integer (by omega)⟩

open Classical in
private theorem bGraph_count (y : Value.{u}) :
    bGraph.count y = if y = one then 1 else if y = two then 2 else if y = three then 3 else 0 := by
  by_cases hy : y ∈ [one.{u}, two, three]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;>
      simp [Graph.count, Graph.copies, Graph.lookup_ofFn, integer_ne, Value.asInt_integer]
  · rw [Graph.count_of_not_mem (by simpa using hy)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simp [hy.1, hy.2.1, hy.2.2]

private theorem bGraph_bag : bGraph.{u}.IsBag := by
  intro x y hr
  obtain ⟨hx, rfl⟩ := Graph.relates_ofFn.mp hr
  simp only [SetData.mem_enum, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  exacts [⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩]

private theorem bGraph_finite : bGraph.{u}.domain.Finite := by
  simpa using SetData.finite_enum [one.{u}, two, three]

private theorem eval_subBag_b : Value.subBag invalid (.function bGraph.{u}) = .set bGraph.subBags :=
  Value.subBag_function invalid bGraph_bag bGraph_finite

/-! ### The parsed fixture -/

/-- `SubBag(B)` is the set of bags whose counts are bounded by `B`'s, and has
`2 * 3 * 4 = 24` members. -/
private theorem parsed_subs :
    eval policy collection invalid valuation subs = .set bGraph.subBags ∧
      (∀ v, bGraph.subBags.mem v ↔ ∃ h : Graph.{u}, v = .function h ∧ h.IsBag ∧ ∀ x, h.count x ≤ bGraph.count x) ∧
      bGraph.{u}.subBags.cardinality = some 24 := by
  refine ⟨?_, fun _ => Graph.mem_subBags, ?_⟩
  · show ev policy collection invalid valuation (.external subBagId 1 rfl [_]) _ = _
    rw [ev_subBag, ev_b, eval_subBag_b]
  · rw [Graph.subBags, Graph.domain_ofFn, Graph.cardinality_subBagsOn_enum keys_nodup]
    simp [bGraph_count, integer_ne]

/-- `SubBag(EmptyBag) = {EmptyBag}`. -/
private theorem parsed_emptySubs :
    eval policy collection invalid valuation emptySubs = .set (SetData.enum [.function (Graph.setToBag .empty)]) := by
  show ev policy collection invalid valuation (.external subBagId 1 rfl [_]) _ = _
  rw [ev_subBag, ev_const policy collection invalid valuation (s := SetData.enum []) rfl]
  rw [show (Graph.ofFn (SetData.enum []) fun _ => Value.integer.{u} ((1 : Nat) : Int)) = Graph.setToBag .empty from rfl,
    Value.subBag_function invalid (Graph.isBag_setToBag _)
      (by rw [Graph.domain_setToBag]; exact SetData.finite_enum []),
    Graph.subBags, Graph.domain_setToBag, Graph.subBagsOn_empty, Graph.tuple_nil_eq_emptyBag]

/-- `SubBag([n \in {5} |-> 2])` has three members: `EmptyBag`, one copy and
two copies of `5`, and no three copies. -/
private theorem parsed_singleSubs : ∃ s : SetData.{u},
    eval policy collection invalid valuation singleSubs = .set s ∧ s.cardinality = some 3 ∧
      s.mem (.function (Graph.setToBag .empty)) ∧
      s.mem (.function (Graph.ofFn (SetData.enum [.integer 5]) fun _ => .integer 1)) ∧
      s.mem (.function (Graph.ofFn (SetData.enum [.integer 5]) fun _ => .integer 2)) ∧
      ¬ s.mem (.function (Graph.ofFn (SetData.enum [.integer 5]) fun _ => .integer 3)) := by
  let g : Graph.{u} := Graph.ofFn (SetData.enum [.integer 5]) fun _ => .integer 2
  have bag : g.IsBag := const_bag _ (by omega)
  refine ⟨g.subBags, ?_, ?_, Graph.emptyBag_mem_subBags g, ?_, Graph.IsBag.self_mem_subBags bag, ?_⟩
  · show ev policy collection invalid valuation (.external subBagId 1 rfl [_]) _ = _
    rw [ev_subBag, ev_const policy collection invalid valuation (s := SetData.enum [.integer 5]) rfl]
    exact Value.subBag_function invalid bag (by simpa using SetData.finite_enum _)
  · rw [Graph.subBags, Graph.domain_ofFn, Graph.cardinality_subBagsOn_enum (List.nodup_singleton _)]
    simp [g, count_const]
  · refine Graph.mem_subBags.mpr ⟨_, rfl, const_bag _ (by omega), fun y => ?_⟩
    simp only [g, count_const]
    split <;> omega
  · rintro m
    obtain ⟨h, e, -, hc⟩ := Graph.mem_subBags.mp m
    cases Value.function_injective e
    have := hc (.integer 5)
    simp [g, count_const] at this

/-- Members: `EmptyBag`, `B` itself and `[n \in {2, 3} |-> 2]`. -/
private theorem parsed_members :
    eval policy collection invalid valuation hasEmpty = .boolean true ∧
    eval policy collection invalid valuation hasSelf = .boolean true ∧
    eval policy collection invalid valuation hasPart = .boolean true := by
  refine ⟨?_, ?_, ?_⟩
  · show ev policy collection invalid valuation (.mem false _ (.external subBagId 1 rfl [_])) _ = _
    rw [ev_mem, ev_subBag, ev_b, eval_subBag_b, ev_const policy collection invalid valuation (s := SetData.enum []) rfl,
      Value.mem_set]
    exact ofProp_true policy (Graph.emptyBag_mem_subBags bGraph)
  · show ev policy collection invalid valuation (.mem false _ (.external subBagId 1 rfl [_])) _ = _
    rw [ev_mem, ev_subBag, ev_b, ev_b, eval_subBag_b, Value.mem_set]
    exact ofProp_true policy bGraph_bag.self_mem_subBags
  · show ev policy collection invalid valuation (.mem false _ (.external subBagId 1 rfl [_])) _ = _
    rw [ev_mem, ev_subBag, ev_b, eval_subBag_b,
      ev_const policy collection invalid valuation (s := SetData.enum [two, three]) rfl, Value.mem_set]
    refine ofProp_true policy (Graph.mem_subBags.mpr ⟨_, rfl, const_bag _ (by omega), fun y => ?_⟩)
    rw [count_const, bGraph_count]
    by_cases h2 : y = two
    · subst h2; simp [integer_ne]
    · by_cases h3 : y = three
      · subst h3; simp [integer_ne]
      · simp [h2, h3]

/-- Non-members: a count above `B`'s (`[n \in {2} |-> 3]`), a key absent from
`B` (`[n \in {4} |-> 1]`) and a zero multiplicity (`[n \in {1} |-> 0]`), which
is below `B` by the `\sqsubseteq` body but is not a bag. -/
private theorem parsed_nonMembers :
    eval policy collection invalid valuation tooMany = .boolean false ∧
    eval policy collection invalid valuation absentKey = .boolean false ∧
    eval policy collection invalid valuation zeroMember = .boolean false := by
  refine ⟨?_, ?_, ?_⟩
  · show ev policy collection invalid valuation (.mem false _ (.external subBagId 1 rfl [_])) _ = _
    rw [ev_mem, ev_subBag, ev_b, eval_subBag_b,
      ev_const policy collection invalid valuation (s := SetData.enum [two]) rfl, Value.mem_set]
    refine ofProp_false policy fun m => ?_
    obtain ⟨h, e, -, hc⟩ := Graph.mem_subBags.mp m
    cases Value.function_injective e
    have := hc two
    simp [count_const, bGraph_count, integer_ne] at this
  · show ev policy collection invalid valuation (.mem false _ (.external subBagId 1 rfl [_])) _ = _
    rw [ev_mem, ev_subBag, ev_b, eval_subBag_b,
      ev_const policy collection invalid valuation (s := SetData.enum [.integer 4]) rfl, Value.mem_set]
    refine ofProp_false policy fun m => ?_
    obtain ⟨h, e, -, hc⟩ := Graph.mem_subBags.mp m
    cases Value.function_injective e
    have := hc (.integer 4)
    simp [count_const, bGraph_count, integer_ne] at this
  · show ev policy collection invalid valuation (.mem false _ (.external subBagId 1 rfl [_])) _ = _
    rw [ev_mem, ev_subBag, ev_b, eval_subBag_b,
      ev_const policy collection invalid valuation (s := SetData.enum [one]) rfl, Value.mem_set]
    refine ofProp_false policy fun m => ?_
    obtain ⟨h, e, hb, -⟩ := Graph.mem_subBags.mp m
    cases Value.function_injective e
    obtain ⟨n, pos, eq⟩ := hb one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : ((0 : Nat) : Int) = n := Value.integer_injective eq
    omega

/-- A non-function, a zero or Boolean multiplicity and an infinite domain
reach the fixed policy. -/
private theorem parsed_policies :
    eval policy collection invalid valuation nonFunction = invalid .subBag (.boolean true) ∧
    eval policy collection invalid valuation zeroBag =
      invalid .subBag (.function (Graph.ofFn (SetData.enum [one]) fun _ => .integer 0)) ∧
    eval policy collection invalid valuation booleanBag =
      invalid .subBag (.function (Graph.ofFn (SetData.enum [one]) fun _ => .boolean true)) ∧
    eval policy collection invalid valuation infiniteBag =
      invalid .subBag (.function (Graph.setToBag SetData.naturals)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Value.subBag invalid (.boolean true) = _
    exact Value.subBag_nonfunction invalid (Value.asFunction_boolean true)
  · show ev policy collection invalid valuation (.external subBagId 1 rfl [_]) _ = _
    rw [ev_subBag, ev_const policy collection invalid valuation (s := SetData.enum [one]) rfl]
    refine Value.subBag_undefined invalid fun h => ?_
    obtain ⟨n, pos, eq⟩ := h.1 one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    have : ((0 : Nat) : Int) = n := Value.integer_injective eq
    omega
  · show ev policy collection invalid valuation (.external subBagId 1 rfl [_]) _ = _
    rw [ev_subBag, ev_function policy collection invalid valuation (s := SetData.enum [one]) rfl]
    refine Value.subBag_undefined invalid fun h => ?_
    obtain ⟨n, -, eq⟩ := h.1 one _ (Graph.relates_ofFn.mpr ⟨by simp, rfl⟩)
    exact Value.integer_ne_boolean _ _ eq.symm
  · show ev policy collection invalid valuation (.external subBagId 1 rfl [_]) _ = _
    rw [ev_subBag, ev_const policy collection invalid valuation (s := SetData.naturals) rfl]
    exact Value.subBag_undefined invalid fun h => SetData.not_finite_naturals (by simpa using h.2)

/-! ### The pinned recursion on the fixture bag -/

/-- On `B`, the pinned `Biggest` is `3` for any `numeric` and choice policy,
and every solution of the `RSB` equation for any choice policy has the value
`SubBag(B)` at `B`. -/
private theorem reference_b (numeric : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    {rsb : Graph.{u} → SetData.{u}} (hrsb : bGraph.SolvesSubBagRecursion choice 3 rsb) :
    bGraph.biggest numeric choice = .integer 3 ∧ rsb bGraph = bGraph.subBags := by
  refine ⟨?_, Graph.subBag_reference_unique choice bGraph_bag bGraph_finite (fun x => ?_) hrsb⟩
  · obtain ⟨n, hn, le, att⟩ := Graph.biggest_of_bag numeric choice bGraph_bag bGraph_finite
    rw [hn]
    have h3 := le three
    rw [bGraph_count] at h3
    rcases att with rfl | ⟨x, -, hx⟩
    · simp [integer_ne] at h3
    · rw [bGraph_count] at hx
      have : n ≤ 3 := by split_ifs at hx <;> omega
      have : 3 ≤ n := by simpa [integer_ne] using h3
      rw [show n = 3 by omega]
      rfl
  · rw [bGraph_count]
    split_ifs <;> omega

open Lean in
run_cmd do
  let declarations := [``parsed_subs, ``parsed_emptySubs, ``parsed_singleSubs, ``parsed_members,
    ``parsed_nonMembers, ``parsed_policies, ``reference_b,
    ``Graph.mem_subBagsOn, ``Graph.mem_subBags, ``Graph.mem_subBags_iff_subbag, ``Graph.IsBag.self_mem_subBags,
    ``Graph.tuple_nil_eq_emptyBag, ``Graph.emptyBag_mem_subBags, ``Graph.function_eq_tuple_nil,
    ``Graph.subBagsOn_empty, ``Graph.mem_combine, ``Graph.subBagsOn_remove, ``Graph.mem_subBagList,
    ``Graph.subBagsOn_enum, ``Graph.nodup_subBagList, ``Graph.length_subBagList,
    ``Graph.cardinality_subBagsOn_enum, ``Graph.cardinality_subBags, ``Graph.biggest_of_bag,
    ``Graph.biggest_eq, ``Graph.mem_rsbDomain, ``Graph.mem_rsbDomain_self, ``Graph.not_mem_rsbDomain_of_zero,
    ``Graph.subBag_reference, ``Graph.subBag_reference_unique_at, ``Graph.subBag_reference_unique,
    ``Graph.subBag_reference_not_unique, ``Value.subBag_function, ``Value.subBag_undefined,
    ``Value.subBag_nonfunction]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "SubBag source equations, subbag laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.SubBagSource
