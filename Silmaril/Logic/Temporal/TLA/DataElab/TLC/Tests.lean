module

import all Silmaril.Logic.Temporal.TLA.DataElab.TLC.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.TLC.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

namespace Silmaril.Logic.Temporal.TLA.DataElab.TLCSource

open Resolution Data.Tagged TLC

private abbrev Expr := Term signature .collections
private meta abbrev root : ModuleId := "fixture/TLCSource"

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def standards : TermElabM Standards :=
  return ⟨← parse (include_str "Fixtures/standard/Naturals.tla"),
    ← parse (include_str "Fixtures/standard/Sequences.tla"),
    ← parse (include_str "Fixtures/standard/FiniteSets.tla"),
    ← parse (include_str "Fixtures/standard/TLC.tla")⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("TLC", tlcId)]

private def resolveFixture (source : Surface.Module) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM Checked := do
  ofExcept ((TLC.resolve (← standards) ((root, .parsed source links) :: sources) root).mapError reprStr)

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
  | .ite c yes no => return node ``Term.ite #[← quoteTerm c, ← quoteTerm yes, ← quoteTerm no]
  | .enum args => return node ``Term.enum #[← terms args]
  | .setUnion _ l r => return node ``Term.setUnion #[enabled, ← quoteTerm l, ← quoteTerm r]
  | .graphDomain _ arg => return node ``Term.graphDomain #[enabled, ← quoteTerm arg]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← parse (include_str "Fixtures/TLCSource.tla"))
  quoteTerm (← lower checked name)

private def decoyId : ModuleId := "fixture/decoy/TLC"

/-- A module named TLC under another identity keeps its own bodies. -/
private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse "---- MODULE TLC ----\nd :> e == 5\nf @@ g == 7\n===="
  let source ← parse "---- MODULE Decoy ----\nEXTENDS TLC\nOther == 1 :> 10 @@ 2 :> 20\n===="
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("TLC", decoyId)]
  let uses := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  for unit in [0, 1] do
    unless uses.contains (.declared ⟨decoyId, [.unit unit]⟩) do
      throwError "decoy declaration {unit} is not the resolved origin"
  if uses.any (fun id => match id with | .declared site => site.moduleId == tlcId | _ => false) then
    throwError "a decoy reference resolved to the pinned TLC module"
  quoteTerm (← lower checked name)

-- The selected TLC declarations, and the withheld tool helpers.
run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let source ← parse (include_str "Fixtures/TLCSource.tla")
  let checked ← resolveFixture source
  let some tlc := checked.registry.moduleAt tlcId | throwError "missing pinned TLC"
  let expected : List (Nat × String) := [(3, "Print"), (4, "PrintT"), (5, "Assert"), (6, "JavaTime"),
    (7, "TLCGet"), (8, "TLCSet"), (11, "Permutations"), (12, "SortSeq"), (13, "RandomElement"),
    (14, "Any"), (15, "ToString"), (16, "TLCEval")]
  for (unit, name) in expected do
    unless tlc.exports.any (fun b => b.id == .declared ⟨tlcId, [.unit unit]⟩ && b.name == .ident name) do
      throwError "unexpected pinned TLC declaration at unit {unit}"
  for (unit, name) in [(singletonUnit, ":>"), (overlayUnit, "@@")] do
    unless tlc.exports.any (fun b => b.id == .declared ⟨tlcId, [.unit unit]⟩ &&
        b.name == .symbol .infix name && b.slots == [.expression, .expression]) do
      throwError "unexpected pinned {name} declaration"
  -- The three LOCAL INSTANCEs export nothing through TLC.
  if tlc.exports.any (fun b => match b.id with
      | .declared site => site.moduleId != tlcId | _ => true) then
    throwError "a LOCAL INSTANCE declaration is visible through TLC"
  let .function _ overlay _ _ (.setUnion _ _ _) (.ite _ _ _) ← lower checked "Both"
    | throwError "unexpected @@ term"
  unless overlay == ⟨tlcId, [.unit overlayUnit, .body]⟩ do throwError "@@ did not expand its own body"
  let .error ⟨_, .duplicateModuleId _⟩ := TLC.resolve pinned
      [(root, .parsed source imports), (tlcId, .signature "TLC" [] [])] root
    | throwError "caller input replaced the reserved TLC module"
  -- Tool helpers and unadmitted helpers have no denotation, whatever their placeholder bodies.
  let tools ← parse ("---- MODULE Tools ----\nEXTENDS Naturals, TLC\n" ++
    "P == Print(1, 2)\nPT == PrintT(1)\nA == Assert(TRUE, 1)\nJ == JavaTime\nG == TLCGet(1)\n" ++
    "S == TLCSet(1, 2)\nPe == Permutations({1})\nR == RandomElement({1})\nAn == Any\n" ++
    "T == ToString(1)\nE == TLCEval(1)\n====")
  let toolChecked ← resolveFixture tools
  for (unit, target) in [(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 11), (7, 13), (8, 14),
      (9, 15), (10, 16)] do
    let result := toolChecked.lowerState 48 (.declared ⟨root, [.unit unit]⟩)
    let .error (.lowering ⟨_, .missingPrimitive rejected⟩) := result
      | throwError "TLC unit {target} acquired a denotation: {reprStr (result.map (·.term))}"
    unless rejected == .declared ⟨tlcId, [.unit target]⟩ do
      throwError "unexpected rejected TLC ID {reprStr rejected}"
  logInfo "Pinned TLC IDs, body expansion, reserved identity and withheld tool helpers passed"

end

private def both : Expr := by_elab emit "Both"
private def shared : Expr := by_elab emit "Shared"
private def leftOnly : Expr := by_elab emit "LeftOnly"
private def rightOnly : Expr := by_elab emit "RightOnly"
private def keys : Expr := by_elab emit "Keys"
private def flipped : Expr := by_elab emit "Flipped"
private def emptyLeft : Expr := by_elab emit "EmptyLeft"
private def grouped : Expr := by_elab emit "Grouped"
private def outOfDomain : Expr := by_elab emit "OutOfDomain"
private def nonFunction : Expr := by_elab emit "NonFunction"
private def decoy : Expr := by_elab emitDecoy "Other"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

private noncomputable abbrev ev (term : Expr) (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy) valuation w

private noncomputable def eval (term : Expr) : Value.{u} :=
  ev policy collection valuation term (fun _ => .set .empty)

private theorem ev_function {site : Site} {binder : BindingId} {slot : Nat} {bound body : Expr}
    {s : SetData.{u}} {w : Nat → Value.{u}} (hb : ev policy collection valuation bound w = .set s) :
    ev policy collection valuation (.function rfl site binder slot bound body) w =
      .function (Graph.ofFn s fun x => ev policy collection valuation body (withWitness w slot x)) := by
  change (policy.collectionOperations collection).function (ev policy collection valuation bound w)
    (fun x => ev policy collection valuation body (withWitness w slot x)) = _
  rw [hb]
  simp [Tagged.Policy.collectionOperations]

/-- `d :> e == [x \in {d} |-> e]`, for operands independent of the witnesses. -/
private theorem ev_singleton {site : Site} {binder : BindingId} {slot : Nat} {key value : Expr}
    {d e : Value.{u}} {w : Nat → Value.{u}} (hd : ev policy collection valuation key w = d)
    (he : ∀ w, ev policy collection valuation value w = e) :
    ev policy collection valuation (.function rfl site binder slot (.enum [key]) value) w =
      .function (Graph.singleton d e) := by
  rw [ev_function policy collection valuation (s := SetData.enum [d])
    (by change Value.set (SetData.enum [ev policy collection valuation key w]) = _; rw [hd])]
  simp only [he]
  rfl

private theorem ev_domain {operand : Expr} {g : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ev policy collection valuation operand w = .function g) :
    ev policy collection valuation (.graphDomain rfl operand) w = .set g.domain := by
  change Value.domain policy.numeric (ev policy collection valuation operand w) = _
  rw [hg, Value.domain_function]

private theorem ev_index {fn key : Expr} {w : Nat → Value.{u}} :
    ev policy collection valuation (.index rfl fn key) w =
      Value.apply policy.numeric (ev policy collection valuation fn w)
        (ev policy collection valuation key w) := rfl

/-- The lowered term of the pinned `@@` body, after expanding `DOMAIN`. -/
private def overlayTerm (site : Site) (binder : BindingId) (slot : Nat) (left right : Expr) : Expr :=
  .function rfl site binder slot (.setUnion rfl (.graphDomain rfl left) (.graphDomain rfl right))
    (.ite (.mem false (.witness slot) (.graphDomain rfl left)) (.index rfl left (.witness slot))
      (.index rfl right (.witness slot)))

/-- Every expansion of the pinned `@@` body whose operands denote graphs is the overlay. -/
private theorem ev_overlay {site : Site} {binder : BindingId} {slot : Nat} {left right : Expr}
    {g h : Graph.{u}} {w : Nat → Value.{u}}
    (hg : ∀ w, ev policy collection valuation left w = .function g)
    (hh : ∀ w, ev policy collection valuation right w = .function h) :
    ev policy collection valuation (overlayTerm site binder slot left right) w =
      .function (Graph.overlay g h) := by
  classical
  have bound : ev policy collection valuation
      (.setUnion rfl (.graphDomain rfl left) (.graphDomain rfl right)) w = .set (g.domain.union h.domain) := by
    change (policy.collectionOperations collection).setUnion
      (ev policy collection valuation (.graphDomain rfl left) w)
      (ev policy collection valuation (.graphDomain rfl right) w) = _
    rw [ev_domain policy collection valuation (hg w), ev_domain policy collection valuation (hh w),
      Tagged.Policy.setUnion_set]
  rw [overlayTerm, ev_function policy collection valuation bound, Graph.overlay_reference policy.numeric]
  congr 2
  funext x
  change (let value := policy.booleans.ofProp (Value.mem (withWitness w slot x slot)
      (ev policy collection valuation (.graphDomain rfl left) (withWitness w slot x)))
    if policy.booleans.IsBoolean value then
      if policy.booleans.holds value then
        Value.apply policy.numeric (ev policy collection valuation left (withWitness w slot x))
          (withWitness w slot x slot)
      else Value.apply policy.numeric (ev policy collection valuation right (withWitness w slot x))
          (withWitness w slot x slot)
    else policy.booleans.invalid .conditional [value, _, _]) = _
  rw [ev_domain policy collection valuation (hg _), hg, hh]
  simp only [withWitness, ite_true]
  by_cases hm : g.domain.mem x <;>
    simp [Booleans.ofProp, Booleans.IsBoolean, Tagged.Policy.booleans, hm, Value.isTrue,
      Value.boolean_injective.eq_iff]

private theorem ev_eq {left right : Expr} {w : Nat → Value.{u}} :
    ev policy collection valuation (.eq false left right) w =
      policy.booleans.ofProp (ev policy collection valuation left w =
        ev policy collection valuation right w) := rfl

private theorem ofProp_true {p : Prop} (h : p) : policy.booleans.ofProp p = .boolean true := by
  simp [Booleans.ofProp, Tagged.Policy.booleans, h]

/-! ### The parsed fixture -/

private noncomputable abbrev int (n : Int) : Value.{u} := .integer n

private theorem ev_numeral (n : Nat) (w : Nat → Value.{u}) :
    ev policy collection valuation (.numeral n) w = int n := rfl

/-- The term denotes the graph under every witness assignment. -/
private def Denotes (term : Expr) (graph : Graph.{u}) : Prop :=
  ∀ w, ev policy collection valuation term w = .function graph

private theorem denotes_singleton {site : Site} {binder : BindingId} {slot a b : Nat} :
    Denotes policy collection valuation
      (.function rfl site binder slot (.enum [.numeral a]) (.numeral b))
      (Graph.singleton (int a) (int b)) :=
  fun _ => ev_singleton policy collection valuation rfl (fun _ => rfl)

private theorem denotes_overlay {site : Site} {binder : BindingId} {slot : Nat} {left right : Expr}
    {g h : Graph.{u}} (hg : Denotes policy collection valuation left g)
    (hh : Denotes policy collection valuation right h) :
    Denotes policy collection valuation (overlayTerm site binder slot left right) (Graph.overlay g h) :=
  fun _ => ev_overlay policy collection valuation hg hh

/-- `1 :> 10 @@ 2 :> 20`, `2 :> 30 @@ 3 :> 40` and `F @@ G`. -/
private noncomputable abbrev fGraph : Graph.{u} :=
  Graph.overlay (Graph.singleton (int 1) (int 10)) (Graph.singleton (int 2) (int 20))
private noncomputable abbrev gGraph : Graph.{u} :=
  Graph.overlay (Graph.singleton (int 2) (int 30)) (Graph.singleton (int 3) (int 40))
private noncomputable abbrev bothGraph : Graph.{u} := Graph.overlay fGraph gGraph

private theorem denotes_f {site : Site} {binder : BindingId} {slot : Nat} {site₁ : Site}
    {binder₁ : BindingId} {slot₁ : Nat} {site₂ : Site} {binder₂ : BindingId} {slot₂ : Nat} :
    Denotes policy collection valuation (overlayTerm site binder slot
      (.function rfl site₁ binder₁ slot₁ (.enum [.numeral 1]) (.numeral 10))
      (.function rfl site₂ binder₂ slot₂ (.enum [.numeral 2]) (.numeral 20))) fGraph :=
  denotes_overlay policy collection valuation (denotes_singleton policy collection valuation)
    (denotes_singleton policy collection valuation)

private theorem denotes_g {site : Site} {binder : BindingId} {slot : Nat} {site₁ : Site}
    {binder₁ : BindingId} {slot₁ : Nat} {site₂ : Site} {binder₂ : BindingId} {slot₂ : Nat} :
    Denotes policy collection valuation (overlayTerm site binder slot
      (.function rfl site₁ binder₁ slot₁ (.enum [.numeral 2]) (.numeral 30))
      (.function rfl site₂ binder₂ slot₂ (.enum [.numeral 3]) (.numeral 40))) gGraph :=
  denotes_overlay policy collection valuation (denotes_singleton policy collection valuation)
    (denotes_singleton policy collection valuation)

private theorem denotes_both : Denotes policy collection valuation both bothGraph :=
  denotes_overlay policy collection valuation (denotes_f policy collection valuation)
    (denotes_g policy collection valuation)

/-- The checked expansions, exposed as equations between closed lowered terms. -/
private theorem shapes :
    shared = .eq false (.index rfl both (.numeral 2)) (.numeral 20) ∧
    leftOnly = .eq false (.index rfl both (.numeral 1)) (.numeral 10) ∧
    rightOnly = .eq false (.index rfl both (.numeral 3)) (.numeral 40) ∧
    keys = .eq false (.graphDomain rfl both) (.enum [.numeral 1, .numeral 2, .numeral 3]) ∧
    outOfDomain = .index rfl both (.numeral 4) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem int_eq_iff {a b : Int} : int.{u} a = int b ↔ a = b := Value.integer_injective.eq_iff

/-- Left priority at the shared key `2`, and the exclusive keys `1` and `3`. -/
private theorem both_lookups :
    bothGraph.{u}.lookup (int 1) = some (int 10) ∧ bothGraph.{u}.lookup (int 2) = some (int 20) ∧
      bothGraph.{u}.lookup (int 3) = some (int 40) ∧ bothGraph.{u}.lookup (int 4) = none ∧
      (Graph.overlay gGraph fGraph).lookup (int.{u} 2) = some (int 30) := by
  simp [Graph.lookup_overlay, Graph.lookup_singleton, int_eq_iff]

private theorem both_domain : bothGraph.{u}.domain = SetData.enum [int 1, int 2, int 3] :=
  SetData.ext fun x => by simp [or_assoc, or_left_comm]

private theorem apply_of_lookup {graph : Graph.{u}} {k v : Value.{u}} (h : graph.lookup k = some v) :
    Value.apply policy.numeric (.function graph) k = v := by
  simp [Value.apply, h]

/-- `Both[2] = 20`, `Both[1] = 10`, `Both[3] = 40`, `DOMAIN Both = {1, 2, 3}` and `(G @@ F)[2] = 30`. -/
private theorem parsed_lookups :
    eval policy collection valuation shared = .boolean true ∧
    eval policy collection valuation leftOnly = .boolean true ∧
    eval policy collection valuation rightOnly = .boolean true ∧
    eval policy collection valuation keys = .boolean true ∧
    eval policy collection valuation flipped = .boolean true := by
  obtain ⟨hs, hl, hr, hk, -⟩ := shapes
  obtain ⟨l1, l2, l3, -, l2'⟩ := both_lookups.{u}
  obtain ⟨t, hf, ht⟩ : ∃ t, flipped = .eq false (.index rfl t (.numeral 2)) (.numeral 30) ∧
      Denotes policy collection valuation t (Graph.overlay gGraph fGraph) :=
    ⟨_, rfl, denotes_overlay policy collection valuation (denotes_g policy collection valuation)
      (denotes_f policy collection valuation)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval, hs, ev_eq, ev_index, denotes_both, ev_numeral, ev_numeral]
    exact ofProp_true policy (apply_of_lookup policy l2)
  · rw [eval, hl, ev_eq, ev_index, denotes_both, ev_numeral, ev_numeral]
    exact ofProp_true policy (apply_of_lookup policy l1)
  · rw [eval, hr, ev_eq, ev_index, denotes_both, ev_numeral, ev_numeral]
    exact ofProp_true policy (apply_of_lookup policy l3)
  · rw [eval, hk, ev_eq, ev_domain policy collection valuation (denotes_both policy collection valuation _),
      both_domain]
    exact ofProp_true policy rfl
  · rw [eval, hf, ev_eq, ev_index, ht, ev_numeral, ev_numeral]
    exact ofProp_true policy (apply_of_lookup policy l2')

/-- `[k \in {} |-> 0] @@ F = F` and `(F @@ G) @@ 4 :> 50 = F @@ (G @@ 4 :> 50)`. -/
private theorem parsed_algebra :
    eval policy collection valuation emptyLeft = .boolean true ∧
    eval policy collection valuation grouped = .boolean true := by
  obtain ⟨l, r, he, hl, hr⟩ : ∃ l r, emptyLeft = .eq false l r ∧
      Denotes policy collection valuation l
        (Graph.overlay (Graph.ofFn SetData.empty fun _ => int 0) fGraph) ∧
      Denotes policy collection valuation r fGraph :=
    ⟨_, _, rfl, denotes_overlay policy collection valuation
      (fun _ => ev_function policy collection valuation (s := SetData.enum []) rfl)
      (denotes_f policy collection valuation), denotes_f policy collection valuation⟩
  obtain ⟨l', r', hg, hl', hr'⟩ : ∃ l r, grouped = .eq false l r ∧
      Denotes policy collection valuation l
        (Graph.overlay (Graph.overlay fGraph gGraph) (Graph.singleton (int 4) (int 50))) ∧
      Denotes policy collection valuation r
        (Graph.overlay fGraph (Graph.overlay gGraph (Graph.singleton (int 4) (int 50)))) :=
    ⟨_, _, rfl,
      denotes_overlay policy collection valuation
        (denotes_overlay policy collection valuation (denotes_f policy collection valuation)
          (denotes_g policy collection valuation))
        (denotes_singleton policy collection valuation),
      denotes_overlay policy collection valuation (denotes_f policy collection valuation)
        (denotes_overlay policy collection valuation (denotes_g policy collection valuation)
          (denotes_singleton policy collection valuation))⟩
  refine ⟨?_, ?_⟩
  · rw [eval, he, ev_eq, hl, hr, Graph.overlay_of_domain_empty_left (by simp)]
    exact ofProp_true policy rfl
  · rw [eval, hg, ev_eq, hl', hr', Graph.overlay_assoc]
    exact ofProp_true policy rfl

/-- An absent key reaches the fixed application policy. A non-function left
operand reaches the policies through the pinned body's own `DOMAIN` and
function constructor, here for policies whose results on it are not sets. -/
private theorem parsed_policies
    (hd : (policy.numeric .domain [.boolean true]).asSet = none)
    (hc : (collection (.setUnion (policy.numeric .domain [.boolean true]) (.set fGraph.domain))).asSet =
      none) :
    eval policy collection valuation outOfDomain = policy.numeric .apply [.function bothGraph, int 4] ∧
    eval policy collection valuation nonFunction = collection (.function
      (collection (.setUnion (policy.numeric .domain [.boolean true]) (.set fGraph.domain)))) := by
  obtain ⟨-, -, -, -, ho⟩ := shapes
  obtain ⟨-, -, -, l4, -⟩ := both_lookups.{u}
  obtain ⟨site, binder, slot, r, hn, hr⟩ : ∃ site binder slot r,
      nonFunction = overlayTerm site binder slot (.boolean true) r ∧
      Denotes policy collection valuation r fGraph :=
    ⟨_, _, _, _, rfl, denotes_f policy collection valuation⟩
  refine ⟨?_, ?_⟩
  · rw [eval, ho, ev_index, denotes_both, ev_numeral]
    simp [Value.apply, l4]
  · rw [eval, hn, overlayTerm]
    change (policy.collectionOperations collection).function
      ((policy.collectionOperations collection).setUnion
        (Value.domain policy.numeric (.boolean true))
        (ev policy collection valuation (.graphDomain rfl r) _)) _ = _
    rw [ev_domain policy collection valuation (hr _),
      Value.domain_nonfunction _ (Value.asFunction_boolean true),
      Tagged.Policy.setUnion_of_asSet_none _ _ (.inl hd)]
    simp only [Tagged.Policy.collectionOperations, hc]

private theorem wrong_origin : eval policy collection valuation decoy = .integer 7 := rfl

open Lean in
run_cmd do
  let declarations := [``both_lookups, ``both_domain, ``parsed_lookups, ``parsed_algebra,
    ``parsed_policies, ``wrong_origin,
    ``Graph.domain_singleton, ``Graph.lookup_singleton, ``Graph.domain_overlay, ``Graph.lookup_overlay,
    ``Graph.lookup_overlay_of_mem_left, ``Graph.lookup_overlay_of_not_mem_left, ``Graph.relates_overlay,
    ``Graph.overlay_reference, ``Graph.overlay_assoc, ``Graph.overlay_self,
    ``Graph.overlay_of_domain_empty_left, ``Graph.overlay_of_domain_empty_right, ``Graph.overlay_of_subset,
    ``Graph.overlay_comm_of_disjoint]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "TLC overlay source equations, reusable laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.TLCSource
