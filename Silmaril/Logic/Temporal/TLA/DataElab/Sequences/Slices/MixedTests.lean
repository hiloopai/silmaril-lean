module

import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! Mixed-operation source examples in the `mixed` profile: pinned `\o`,
`SubSeq` and `Len` composed with pinned `Append`, `Head` and `Tail`, all
expanded from their parsed bodies. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.SequenceMixedSource

open Resolution Data.Tagged Sequences.Slices

private meta abbrev root : ModuleId := "fixture/MixedSource"

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def standards : TermElabM Standards :=
  return ⟨← parse (include_str "Fixtures/standard/Naturals.tla"),
    ← parse (include_str "Fixtures/standard/Sequences.tla")⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]

private def resolveFixture (source : Surface.Module) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM Checked := do
  ofExcept ((resolve (← standards) ((root, .parsed source links) :: sources) root).mapError reprStr)

private def mixedSource : TermElabM Surface.Module := parse (include_str "Fixtures/MixedSource.tla")

private def bindingOf (checked : Checked) (name : String) : TermElabM BindingId := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  return binding.id

private def lower (checked : Checked) (name : String) (profile : Sequences.Slices.Profile := .mixed) :
    TermElabM (Term signature .collections) := do
  let result ← ofExcept ((checked.lowerState 64 (← bindingOf checked name) profile).mapError reprStr)
  return result.term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private partial def quoteTerm (term : Term signature .collections) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``signature) (mkConst ``Fragment.collections)
  let type := head ``Term
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit type (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .ite c yes no => return node ``Term.ite #[← quoteTerm c, ← quoteTerm yes, ← quoteTerm no]
  | .cases arms none =>
    let pair ← Meta.mkAppM ``Prod #[type, type]
    let arms ← arms.mapM fun (guard, result) => do
      Meta.mkAppM ``Prod.mk #[← quoteTerm guard, ← quoteTerm result]
    return node ``Term.cases #[← Meta.mkListLit pair arms, mkApp (mkConst ``Option.none [0]) type]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← terms args]
  | .graphDomain _ arg => return node ``Term.graphDomain #[enabled, ← quoteTerm arg]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .choose slot (some bound) body =>
    return node ``Term.choose #[toExpr slot, ← Meta.mkAppM ``Option.some #[← quoteTerm bound],
      ← quoteTerm body]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .external id arity _ args =>
    let admitted ← Meta.mkDecideProof
      (← Meta.mkEq (mkApp (mkConst ``signature) (toExpr id)) (← Meta.mkAppM ``Option.some #[toExpr arity]))
    return node ``Term.external #[toExpr id, toExpr arity, admitted, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  quoteTerm (← lower (← resolveFixture (← mixedSource)) name)

private def decoyId : ModuleId := "fixture/decoy/Sequences"

/-- A module named Sequences under another identity keeps its own bodies. -/
private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse "---- MODULE Sequences ----\nAppend(s, e) == 5\nHead(s) == 6\nTail(s) == 7\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Sequences\nQ == INSTANCE Sequences\n" ++
    "Appended == Append(<<1>>, 2)\nFirst == Head(<<1>>)\nRest == Q!Tail(<<1>>)\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Sequences", decoyId)]
  let uses := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  if uses.any (fun id => match id with
      | .declared site => site.moduleId == Sequences.sequencesId | _ => false) then
    throwError "a decoy reference resolved to the pinned Sequences module"
  quoteTerm (← lower checked name)

private def expectRejected (checked : Checked) (name : String) (profile : Sequences.Slices.Profile)
    (expected : BindingId) :
    TermElabM Unit := do
  match checked.lowerState 64 (← bindingOf checked name) profile with
  | .error (.lowering ⟨_, .missingPrimitive rejected⟩)
  | .error (.lowering ⟨_, .unsupportedPrimitiveSignature rejected⟩) =>
    unless rejected == expected do throwError "{name} rejected {reprStr rejected}"
  | result => throwError "{name} was not rejected at {reprStr expected}: {reprStr (result.map (·.term))}"

private def pinned (unit : Nat) : BindingId := .declared ⟨Sequences.sequencesId, [.unit unit]⟩

private def isIndexOne (term : Term signature .collections) : Bool :=
  match term with
  | .index _ _ (.numeral 1) => true
  | _ => false

-- Profiles, withheld declarations, caller ownership and redeclaration.
run_cmd Elab.Command.liftTermElabM do
  unless Sequences.Slices.Profile.slices.units == [2, 3, 7] &&
      Sequences.Slices.Profile.mixed.units == [2, 3, 4, 5, 6, 7] do
    throwError "unexpected profile units"
  let checked ← resolveFixture (← mixedSource)
  -- The slices profile still withholds Append, Head and Tail at their pinned IDs.
  for (name, unit) in [("Appended", appendUnit), ("HeadSlice", headUnit), ("TailSlice", tailUnit),
      ("QualifiedHeadSlice", headUnit), ("AppendPrefix", appendUnit), ("HeadTail", headUnit)] do
    expectRejected checked name .slices (pinned unit)
  -- Each mixed operator expands its own pinned body.
  let .eq _ (.function _ site _ _ _ _) _ ← lower checked "Appended" | throwError "unexpected Append term"
  unless site == bodySite concatUnit do throwError "Append did not expand through the pinned \\o"
  let .eq _ head _ ← lower checked "HeadSlice" | throwError "unexpected Head term"
  unless isIndexOne head do throwError "Head did not expand to s[1]"
  let .eq _ (.cases [(_, .function _ site _ _ _ _)] none) _ ← lower checked "TailSlice"
    | throwError "unexpected Tail term"
  unless site == tailArmSite do throwError "Tail did not expand its pinned CASE arm"
  -- The mixed profile withholds Seq and SelectSeq, and unadmitted Naturals stubs.
  let withheld ← parse ("---- MODULE Withheld ----\nEXTENDS Naturals, Sequences\n" ++
    "X == Head(Seq({1}))\nSS == Tail(SelectSeq(<<1>>, LAMBDA e : TRUE))\n" ++
    "M == Append(<<1>>, 2 * 1)\n====")
  let withheldChecked ← resolveFixture withheld
  expectRejected withheldChecked "X" .mixed (pinned 1)
  expectRejected withheldChecked "SS" .mixed (pinned 8)
  expectRejected withheldChecked "M" .mixed (.declared ⟨Sequences.naturalsId, [.unit 3]⟩)
  -- A caller's own Head is its own origin; Q!Head stays pinned.
  let owned ← parse ("---- MODULE Owned ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n" ++
    "Head(s) == 9\nOwn == Head(<<1>>)\nPinned == Q!Head(<<1>>)\n====")
  let ownedChecked ← resolveFixture owned
  let .numeral 9 ← lower ownedChecked "Own" | throwError "the caller's Head did not expand its own body"
  unless isIndexOne (← lower ownedChecked "Pinned") do throwError "Q!Head did not expand the pinned body"
  -- Redeclaring a pinned mixed operator while extending Sequences conflicts at its origin.
  for (text, unit) in [("Head(s) == s\n", headUnit), ("Probe == LET Append(a, b) == a IN 1\n", appendUnit)] do
    let shadow ← parse ("---- MODULE Shadow ----\nEXTENDS Naturals, Sequences\n" ++ text ++ "====")
    match resolve (← standards) [(root, .parsed shadow imports)] root with
    | .error ⟨_, .conflictingName _ origin⟩ =>
      unless origin == pinned unit do throwError "redeclaration conflicted with {reprStr origin}"
    | _ => throwError "a redeclaration of pinned unit {unit} resolved"
  logInfo ("Mixed profile expansion, slices isolation, withheld declarations, ownership and " ++
    "redeclaration passed")

end

private def appended : Expr := by_elab emit "Appended"
private def headSlice : Expr := by_elab emit "HeadSlice"
private def tailSlice : Expr := by_elab emit "TailSlice"
private def sliceAppend : Expr := by_elab emit "SliceAppend"
private def rebuilt : Expr := by_elab emit "Rebuilt"
private def qualifiedHeadSlice : Expr := by_elab emit "QualifiedHeadSlice"
private def qualifiedTailSlice : Expr := by_elab emit "QualifiedTailSlice"
private def headEmpty : Expr := by_elab emit "HeadEmpty"
private def tailEmpty : Expr := by_elab emit "TailEmpty"
private def appendPrefix : Expr := by_elab emit "AppendPrefix"
private def appendLast : Expr := by_elab emit "AppendLast"
private def headTail : Expr := by_elab emit "HeadTail"
private def rotate : Expr := by_elab emit "Rotate"
private def decoyAppended : Expr := by_elab emitDecoy "Appended"
private def decoyFirst : Expr := by_elab emitDecoy "First"
private def decoyRest : Expr := by_elab emitDecoy "Rest"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

private noncomputable abbrev int (n : Int) : Value.{u} := .integer n

private noncomputable def ints (ns : List Int) : Value.{u} := .tuple (ns.map int)

private noncomputable abbrev E (term : Expr) : Value.{u} :=
  eval policy collection valuation term (fun _ => .set .empty)

private theorem num (n : Nat) : Denotes policy collection valuation (.numeral n) (int n) := fun _ => rfl

private theorem denotes_ints (ns : List Nat) :
    Denotes policy collection valuation (.tuple rfl (ns.map .numeral)) (ints (ns.map Int.ofNat)) :=
  fun _ => by
    change Value.tuple (Term.evalList _ _ _ _ _ _ _) = _
    unfold ints
    congr 1
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [List.map_cons, Term.evalList, ih]; rfl

private theorem denotes_of_eq {term : Expr} {v v' : Value.{u}}
    (h : Denotes policy collection valuation term v) (e : v = v') :
    Denotes policy collection valuation term v' := e ▸ h

private theorem eval_eq {left right : Expr} {l r : Value.{u}}
    (hl : Denotes policy collection valuation left l) (hr : Denotes policy collection valuation right r)
    (w : Nat → Value.{u}) :
    eval policy collection valuation (.eq false left right) w = Value.ofProp (l = r) := by
  change policy.booleans.ofProp (eval policy collection valuation left w =
    eval policy collection valuation right w) = _
  rw [hl, hr, Tagged.Policy.ofProp_eq]

private theorem ofProp_true {p : Prop} (h : p) : Value.ofProp.{u} p = .boolean true := by
  simp [Value.ofProp, h]

private theorem slice {ns : List Int} {m n : Int} {result : List Int} (lo : 1 ≤ m)
    (hi : n ≤ ns.length) (ordered : m ≤ n + 1)
    (h : (ns.drop (m - 1).toNat).take (n + 1 - m).toNat = result) :
    Value.subSeq policy.numeric (ints.{u} ns) m n = ints result := by
  rw [ints, Value.subSeq_tuple _ _ lo (by simpa using hi) ordered, ← h]
  simp [ints, List.map_drop, List.map_take]

private theorem denotes_s : Denotes policy collection valuation
    (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) (ints [10, 20, 30]) :=
  denotes_ints policy collection valuation [10, 20, 30]

/-- `S \o T` for the fixture's `S` and `T`. -/
private theorem denotes_st {key a b c d : Nat} : Denotes policy collection valuation
    (concatTerm key a b c d (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])
      (.tuple rfl [.numeral 40, .numeral 50]) (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])
      (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) (.tuple rfl [.numeral 40, .numeral 50])
      (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])) (ints [10, 20, 30, 40, 50]) := by
  have s := denotes_s policy collection valuation
  have t := denotes_ints policy collection valuation [40, 50]
  exact denotes_of_eq policy collection valuation
    (denotes_concatTerm_tuple policy collection valuation s s s s t t) (by simp [ints])

/-- `SubSeq(S \o T, 2, 4) = <<20, 30, 40>>`. -/
private theorem denotes_middle {key k a b c d : Nat} : Denotes policy collection valuation
    (subSeqTerm k (concatTerm key a b c d (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])
      (.tuple rfl [.numeral 40, .numeral 50]) (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])
      (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) (.tuple rfl [.numeral 40, .numeral 50])
      (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])) (.numeral 2) (.numeral 4) (.numeral 2))
      (ints [20, 30, 40]) :=
  denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (denotes_st policy collection valuation)
      (num policy collection valuation 2) (num policy collection valuation 4)
      (num policy collection valuation 2))
    (slice policy (ns := [10, 20, 30, 40, 50]) (by omega) (by simp) (by omega) rfl)

/-! ### Constant compositions -/

/-- `Append(S, 40)`, `Head(SubSeq(S \o T, 2, 4))`, `Tail(SubSeq(S \o T, 2, 4))`,
`SubSeq(Append(S \o T, 60), 5, 6)` and `<<Head(S)>> \o Tail(S)`. -/
private theorem parsed_mixed :
    E policy collection valuation appended = .boolean true ∧
    E policy collection valuation headSlice = .boolean true ∧
    E policy collection valuation tailSlice = .boolean true ∧
    E policy collection valuation sliceAppend = .boolean true ∧
    E policy collection valuation rebuilt = .boolean true := by
  have s := denotes_s policy collection valuation
  have middle := fun {key k a b c d : Nat} =>
    denotes_middle policy collection valuation (key := key) (k := k) (a := a) (b := b) (c := c) (d := d)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation
      (denotes_appendTerm_tuple policy collection valuation s s s s (num policy collection valuation 40)
        (num policy collection valuation 40))
      (denotes_ints policy collection valuation [10, 20, 30, 40]) _).trans (ofProp_true (by simp [ints]))
  · exact (eval_eq policy collection valuation (denotes_headTerm_cons policy collection valuation middle)
      (num policy collection valuation 20) _).trans (ofProp_true rfl)
  · exact (eval_eq policy collection valuation
      (denotes_tailTerm_cons policy collection valuation middle middle middle)
      (denotes_ints policy collection valuation [30, 40]) _).trans (ofProp_true rfl)
  · have st := fun {key a b c d : Nat} =>
      denotes_st policy collection valuation (key := key) (a := a) (b := b) (c := c) (d := d)
    have app := fun {key a b c d k a' b' c' d' : Nat} =>
      have joined := st (key := k) (a := a') (b := b') (c := c') (d := d')
      denotes_of_eq policy collection valuation
        (denotes_appendTerm_tuple policy collection valuation (key := key) (a := a) (b := b) (c := c)
          (d := d) joined joined joined joined (num policy collection valuation 60)
          (num policy collection valuation 60))
        (show _ = ints [10, 20, 30, 40, 50, 60] by simp [ints])
    exact (eval_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation app (num policy collection valuation 5)
        (num policy collection valuation 6) (num policy collection valuation 5))
      (denotes_ints policy collection valuation [50, 60]) _).trans
      (ofProp_true (slice policy (ns := [10, 20, 30, 40, 50, 60]) (by omega) (by simp) (by omega) rfl))
  · have first := denotes_singleton policy collection valuation
      (denotes_headTerm_cons policy collection valuation s)
    have rest := fun {key slot : Nat} =>
      denotes_tailTerm_cons policy collection valuation (key := key) (slot := slot) s s s
    exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation first first first first rest rest) s _).trans
      (ofProp_true rfl)

/-- The qualified `Q!Head`, `Q!Tail`, `Q!SubSeq` and `Q!\o` lower to the unqualified expansions. -/
private theorem qualified_mixed_eq_unqualified :
    qualifiedHeadSlice = headSlice ∧ qualifiedTailSlice = tailSlice := ⟨rfl, rfl⟩

/-! ### Empty-operand fallbacks -/

/-- `Head(SubSeq(S, 2, 1))` reads `<< >>[1]`, the fixed application policy, and
`Tail(SubSeq(S, 2, 1))` has no true CASE arm and no OTHER, the model's
no-witness choice. Pinned TLC reports both as errors. -/
private theorem parsed_empty_fallbacks :
    E policy collection valuation headEmpty = policy.numeric .apply [.tuple [], .integer 1] ∧
    E policy collection valuation tailEmpty = policy.choice.noWitness := by
  have empty := fun {key : Nat} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) (denotes_s policy collection valuation)
      (num policy collection valuation 2) (num policy collection valuation 1)
      (num policy collection valuation 2))
    (Value.subSeq_of_lt _ _ (by omega))
  exact ⟨denotes_headTerm_empty policy collection valuation empty _,
    denotes_tailTerm_empty policy collection valuation empty _⟩

/-! ### State compositions from caller variables -/

private def xId : BindingId := .declared ⟨"fixture/MixedSource", [.unit 12, .member 0]⟩
private def yId : BindingId := .declared ⟨"fixture/MixedSource", [.unit 12, .member 1]⟩

private theorem denotes_len {xs : List Value.{u}}
    (x : Denotes policy collection valuation (.flexible xId) (.tuple xs)) {slot : Nat} :
    Denotes policy collection valuation (lenTerm slot (.flexible xId)) (.integer xs.length) :=
  fun w => (eval_lenTerm policy collection valuation slot x w).trans (Value.lenChoice_tuple _ _ _)

/-- `SubSeq(Append(x, y), 1, Len(x)) = x` and
`Head(SubSeq(Append(x, y), Len(x) + 1, Len(x) + 1)) = y` in every state whose
`x` is a sequence, for every value of `y`. -/
private theorem parsed_append_state (xs : List Value.{u}) (v : Value.{u})
    (hx : valuation.flexible xId = .tuple xs) (hy : valuation.flexible yId = v) :
    E policy collection valuation appendPrefix = .boolean true ∧
    E policy collection valuation appendLast = .boolean true := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple xs) := fun _ => hx
  have y : Denotes policy collection valuation (.flexible yId) v := fun _ => hy
  have app := fun {key a b c d : Nat} => denotes_appendTerm_tuple policy collection valuation
    (key := key) (a := a) (b := b) (c := c) (d := d) x x x x y y
  have len := fun {slot : Nat} => denotes_len policy collection valuation x (slot := slot)
  refine ⟨?_, ?_⟩
  · exact (eval_eq policy collection valuation
      (denotes_of_eq policy collection valuation
        (denotes_subSeqTerm policy collection valuation app (num policy collection valuation 1) len
          (num policy collection valuation 1))
        ((Value.subSeq_prefix _ (xs ++ [v]) (by simp)).trans (by simp))) x _).trans (ofProp_true rfl)
  · have next := fun {slot : Nat} => (fun w => by
      rw [plusTerm, eval_numeric]
      simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply, len w]
      exact Value.add_integer _ _ _ :
      Denotes policy collection valuation (plusTerm (lenTerm slot (.flexible xId)) (.numeral 1))
        (.integer (xs.length + 1)))
    have last := fun {key a b c d k sm sn : Nat} => denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation (key := k) (app (key := key) (a := a) (b := b)
        (c := c) (d := d)) (next (slot := sm)) (next (slot := sn)) (next (slot := sm)))
      ((Value.subSeq_tuple _ (xs ++ [v]) (by omega) (by simp) (by omega)).trans
        (show _ = Value.tuple [v] by
          simp [show ((xs.length : Int) + 1 + 1 - (xs.length + 1)).toNat = 1 by omega]))
    exact (eval_eq policy collection valuation (denotes_headTerm_cons policy collection valuation last)
      y _).trans (ofProp_true rfl)

/-- `<<Head(x)>> \o Tail(x) = x` and
`Tail(Append(x, Head(x))) = SubSeq(x, 2, Len(x)) \o <<Head(x)>>` in every state
whose `x` is a nonempty sequence. -/
private theorem parsed_head_tail_state (first : Value.{u}) (rest : List Value.{u})
    (hx : valuation.flexible xId = .tuple (first :: rest)) :
    E policy collection valuation headTail = .boolean true ∧
    E policy collection valuation rotate = .boolean true := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple (first :: rest)) := fun _ => hx
  have head := denotes_headTerm_cons policy collection valuation x
  have single := denotes_singleton policy collection valuation head
  have tail := fun {key slot : Nat} =>
    denotes_tailTerm_cons policy collection valuation (key := key) (slot := slot) x x x
  have len := fun {slot : Nat} => denotes_len policy collection valuation x (slot := slot)
  refine ⟨?_, ?_⟩
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation single single single single tail tail) x _).trans
      (ofProp_true rfl)
  · have app := fun {key a b c d : Nat} => denotes_appendTerm_tuple policy collection valuation
      (key := key) (a := a) (b := b) (c := c) (d := d) x x x x head head
    have rotated := fun {key a b c d k slot : Nat} =>
      have appended := app (key := key) (a := a) (b := b) (c := c) (d := d)
      denotes_tailTerm_cons policy collection valuation (key := k) (slot := slot) appended appended appended
    have suffix := fun {key slot : Nat} => denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation (key := key) x (num policy collection valuation 2)
        (len (slot := slot))
        (num policy collection valuation 2))
      ((Value.tailBody_eq_subSeq _ _ _).symm.trans (Value.tailBody_cons _ first rest))
    exact (eval_eq policy collection valuation rotated
      (denotes_concatTerm_tuple policy collection valuation suffix suffix suffix suffix single single) _).trans
      (ofProp_true rfl)

/-! ### Wrong origin -/

/-- A module named `Sequences` under another identity keeps its own `Append`,
`Head` and qualified `Tail` bodies. -/
private theorem mixed_wrong_origin :
    E policy collection valuation decoyAppended = .integer 5 ∧
    E policy collection valuation decoyFirst = .integer 6 ∧
    E policy collection valuation decoyRest = .integer 7 := ⟨rfl, rfl, rfl⟩

open Lean in
run_cmd do
  let declarations := [``parsed_mixed, ``qualified_mixed_eq_unqualified, ``parsed_empty_fallbacks,
    ``parsed_append_state, ``parsed_head_tail_state, ``mixed_wrong_origin,
    ``denotes_singleton, ``denotes_appendTerm_tuple, ``eval_headTerm, ``denotes_headTerm_cons,
    ``denotes_headTerm_empty, ``eval_tailArmTerm, ``eval_tailTerm, ``denotes_tailTerm_empty,
    ``denotes_tailTerm_cons, ``Value.tailBody_eq_subSeq, ``Value.tailBody_cons]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Mixed Append/Head/Tail source equations, fallbacks, wrong origin and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.SequenceMixedSource
