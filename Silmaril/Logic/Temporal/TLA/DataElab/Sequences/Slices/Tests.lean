module

import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

namespace Silmaril.Logic.Temporal.TLA.DataElab.SequenceSlicesSource

open Resolution Data.Tagged Sequences.Slices

private meta abbrev root : ModuleId := "fixture/SlicesSource"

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

private def lower (checked : Checked) (name : String) : TermElabM (Term signature .collections) := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  let result ← ofExcept ((checked.lowerState 48 binding.id).mapError reprStr)
  return result.term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private partial def quoteTerm (term : Term signature .collections) : TermElabM Lean.Expr := do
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
  | .ite c yes no => return node ``Term.ite #[← quoteTerm c, ← quoteTerm yes, ← quoteTerm no]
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
  let checked ← resolveFixture (← parse (include_str "Fixtures/SlicesSource.tla"))
  quoteTerm (← lower checked name)

private def decoyId : ModuleId := "fixture/decoy/Sequences"

/-- A module named Sequences under another identity keeps its own bodies. -/
private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse "---- MODULE Sequences ----\ns \\o t == 5\nSubSeq(s, m, n) == 7\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Sequences\n" ++
    "Joined == <<1>> \\o <<2>>\nSliced == SubSeq(<<1>>, 1, 1)\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Sequences", decoyId)]
  let uses := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  for unit in [0, 1] do
    unless uses.contains (.declared ⟨decoyId, [.unit unit]⟩) do
      throwError "decoy declaration {unit} is not the resolved origin"
  if uses.any (fun id => match id with
      | .declared site => site.moduleId == Sequences.sequencesId | _ => false) then
    throwError "a decoy reference resolved to the pinned Sequences module"
  quoteTerm (← lower checked name)

private def expectLowering (checked : Checked) (unit : Nat) (expected : BindingId) : TermElabM Unit := do
  let result := checked.lowerState 48 (.declared ⟨root, [.unit unit]⟩)
  match result with
  | .error (.lowering ⟨_, .missingPrimitive rejected⟩)
  | .error (.lowering ⟨_, .unsupportedPrimitiveSignature rejected⟩) =>
    unless rejected == expected do throwError "unit {unit} rejected {reprStr rejected}"
  | _ => throwError "unit {unit} was not rejected at {reprStr expected}: {reprStr (result.map (·.term))}"

-- Pinned IDs, reserved identity, shadowing and the withheld declarations.
run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let source ← parse (include_str "Fixtures/SlicesSource.tla")
  let checked ← resolveFixture source
  let some sequences := checked.registry.moduleAt Sequences.sequencesId
    | throwError "missing pinned Sequences"
  let expected : List (Nat × Resolution.Name × Nat) := [(1, .ident "Seq", 1), (2, .ident "Len", 1),
    (concatUnit, .symbol .infix "\\o", 2), (4, .ident "Append", 2), (5, .ident "Head", 1),
    (6, .ident "Tail", 1), (subSeqUnit, .ident "SubSeq", 3), (8, .ident "SelectSeq", 2)]
  for (unit, name, arity) in expected do
    unless sequences.exports.any (fun b => b.id == .declared ⟨Sequences.sequencesId, [.unit unit]⟩ &&
        b.name == name && b.slots.length == arity) do
      throwError "unexpected pinned Sequences declaration at unit {unit}"
  unless lenUnit == 2 do throwError "unexpected Len unit"
  -- Sequences' LOCAL INSTANCE of Naturals exports nothing through Sequences.
  if sequences.exports.any (fun b => match b.id with
      | .declared site => site.moduleId != Sequences.sequencesId | _ => true) then
    throwError "a LOCAL INSTANCE declaration is visible through Sequences"
  let .function _ site _ _ _ (.ite _ _ _) ← lower checked "Joined" >>= fun
      | .eq _ left _ => pure left | other => pure other
    | throwError "unexpected \\o term"
  unless site == bodySite concatUnit do throwError "\\o did not expand its own body"
  let .error ⟨_, .duplicateModuleId _⟩ := resolve pinned
      [(root, .parsed source imports), (Sequences.sequencesId, .signature "Sequences" [] [])] root
    | throwError "caller input replaced the reserved Sequences module"
  -- A redeclaration at top level or in a LET conflicts with the pinned origin.
  for (text, unit) in [("SubSeq(s, m, n) == s\n", subSeqUnit),
      ("Probe == LET a \\o b == a IN <<1>> \\o <<2>>\n", concatUnit)] do
    let shadow ← parse ("---- MODULE Shadow ----\nEXTENDS Naturals, Sequences\n" ++ text ++ "====")
    match resolve pinned [(root, .parsed shadow imports)] root with
    | .error ⟨_, .conflictingName _ origin⟩ =>
      unless origin == .declared ⟨Sequences.sequencesId, [.unit unit]⟩ do
        throwError "redeclaration conflicted with {reprStr origin}"
    | _ => throwError "a redeclaration of pinned unit {unit} resolved"
  -- Withheld Sequences declarations and unadmitted Naturals stubs have no denotation.
  let withheld ← parse ("---- MODULE Withheld ----\nEXTENDS Naturals, Sequences\n" ++
    "X == Seq({1})\nA == Append(<<1>>, 2)\nH == Head(<<1>>)\nT == Tail(<<1>>)\n" ++
    "SS == SelectSeq(<<1>>, LAMBDA e : TRUE)\nM == SubSeq(<<1>>, 2 * 1, 3)\n====")
  let withheldChecked ← resolveFixture withheld
  for (unit, target) in [(0, 1), (1, 4), (2, 5), (3, 6), (4, 8)] do
    expectLowering withheldChecked unit (.declared ⟨Sequences.sequencesId, [.unit target]⟩)
  expectLowering withheldChecked 5 (.declared ⟨Sequences.naturalsId, [.unit 3]⟩)
  logInfo "Pinned Sequences IDs, body expansion, reserved identity, shadowing and withheld declarations passed"

/-! ### Qualified calls through a named INSTANCE -/

private def qualifiedSource : TermElabM Surface.Module := parse (include_str "Fixtures/QualifiedSource.tla")

private def emitQualified (name : String) : TermElabM Lean.Expr := do
  quoteTerm (← lower (← resolveFixture (← qualifiedSource)) name)

private def unknownQualified (member : Resolution.Name) : Resolution.Name := .qualified ["Q"] member

private def expectResolution (label body : String) (expected : Resolution.DiagnosticKind) :
    TermElabM Unit := do
  let source ← parse ("---- MODULE Probe ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n" ++ body ++
    "\n====")
  match resolve (← standards) [(root, .parsed source imports)] root with
  | .error ⟨_, kind⟩ =>
    unless kind == expected do throwError "{label} failed with {reprStr kind}"
  | .ok _ => throwError "{label} resolved"

private def isPinnedSubSeq (term : Term signature .collections) : Bool :=
  match term with
  | .function _ site .. => site == bodySite subSeqUnit
  | _ => false

run_cmd Elab.Command.liftTermElabM do
  let checked ← resolveFixture (← qualifiedSource)
  let some host := checked.registry.moduleAt root | throwError "missing fixture module"
  -- One parameter-free plan at unit 0 that targets the reserved Sequences identity.
  let [plan] := host.instances | throwError "expected one INSTANCE plan"
  unless plan.site == ⟨root, [.unit 0]⟩ && plan.target == Sequences.sequencesId &&
      plan.parameters.isEmpty && plan.substitutions.isEmpty do
    throwError "unexpected INSTANCE plan {reprStr plan}"
  -- Each member is a fresh caller-owned ID whose home is the pinned declaration.
  -- The LOCAL INSTANCE of Naturals inside Sequences contributes no member.
  let homes := plan.members.map (·.home)
  unless homes == (List.range 8).map (fun k => .declared ⟨Sequences.sequencesId, [.unit (k + 1)]⟩) do
    throwError "unexpected member homes {reprStr homes}"
  for member in plan.members do
    let .declared site := member.id | throwError "builtin member ID"
    unless site.moduleId == root && member.id != member.home do
      throwError "member {reprStr member.id} is not owned by the caller"
  -- No qualified member is an unqualified binding of the caller.
  if host.exports.any (fun b => match b.id with
      | .declared site => site.moduleId == Sequences.sequencesId | _ => false) then
    throwError "a named INSTANCE exported an unqualified Sequences declaration"
  -- Withheld members fail at their pinned home IDs, as unqualified calls do.
  let withheld ← parse ("---- MODULE Withheld ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n" ++
    "X == Q!Seq({1})\nA == Q!Append(<<1>>, 2)\nH == Q!Head(<<1>>)\nT == Q!Tail(<<1>>)\n" ++
    "SS == Q!SelectSeq(<<1>>, LAMBDA e : TRUE)\nM == Q!SubSeq(<<1>>, 2 * 1, 3)\n====")
  let withheldChecked ← resolveFixture withheld
  for (unit, target) in [(1, 1), (2, 4), (3, 5), (4, 6), (5, 8)] do
    expectLowering withheldChecked unit (.declared ⟨Sequences.sequencesId, [.unit target]⟩)
  expectLowering withheldChecked 6 (.declared ⟨Sequences.naturalsId, [.unit 3]⟩)
  -- Unavailable and malformed qualified names, as pinned SANY reports them.
  expectResolution "Q!Nat" "P == Q!Nat" (.unknownName (unknownQualified (.ident "Nat")))
  expectResolution "Q!Foo" "P == Q!Foo" (.unknownName (unknownQualified (.ident "Foo")))
  expectResolution "Q!SubSeq/2" "P == Q!SubSeq(<<1>>, 1)"
    (.arityMismatch (unknownQualified (.ident "SubSeq")) 3 2)
  expectResolution "bare SubSeq" "P == SubSeq(<<1>>, 1, 1)" (.unknownName (.ident "SubSeq"))
  -- Pinned SANY's grammar has no qualified infix form; the parser also rejects it.
  if let .ok _ := Surface.Parser.parseModule
      "---- MODULE Infix ----\nQ == INSTANCE Sequences\nP == <<1>> Q!\\o <<2>>\n====" then
    throwError "the parser accepted the infix form s Q!\\o t"
  -- A caller definition named SubSeq is its own origin; Q!SubSeq stays pinned.
  let owned ← parse ("---- MODULE Owned ----\nEXTENDS Naturals\nQ == INSTANCE Sequences\n" ++
    "SubSeq(s, m, n) == 7\nOwn == SubSeq(<<1>>, 1, 1)\nPinned == Q!SubSeq(<<1>>, 1, 1)\n====")
  let ownedChecked ← resolveFixture owned
  let .numeral 7 ← lower ownedChecked "Own" | throwError "the caller's SubSeq did not expand its own body"
  unless isPinnedSubSeq (← lower ownedChecked "Pinned") do
    throwError "Q!SubSeq did not expand the pinned body"
  -- A LOCAL named instance is usable in its host and invisible to an extender.
  let hostId : ModuleId := "fixture/QualifiedHost"
  let localHost ← parse ("---- MODULE QualifiedHost ----\nEXTENDS Naturals\n" ++
    "LOCAL Q == INSTANCE Sequences\nHosted == Q!SubSeq(<<1>>, 1, 1)\n====")
  let hostChecked ← resolveFixture localHost [] imports
  unless isPinnedSubSeq (← lower hostChecked "Hosted") do
    throwError "a LOCAL named instance did not expand in its host"
  let extender ← parse "---- MODULE Extender ----\nEXTENDS QualifiedHost\nP == Q!SubSeq(<<1>>, 1, 1)\n===="
  match resolve (← standards) [(root, .parsed extender [("QualifiedHost", hostId)]),
      (hostId, .parsed localHost imports)] root with
  | .error ⟨_, .unknownName (.qualified ["Q"] (.ident "SubSeq"))⟩ => pure ()
  | .error ⟨_, kind⟩ => throwError "LOCAL instance probe failed with {reprStr kind}"
  | .ok _ => throwError "a LOCAL named instance was visible through EXTENDS"
  logInfo "Qualified INSTANCE plan, member ownership, isolation, LOCAL scope and withheld members passed"

/-- A named instance of a module called Sequences under another identity keeps its own bodies. -/
private def emitQualifiedDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse "---- MODULE Sequences ----\ns \\o t == 5\nSubSeq(s, m, n) == 7\n===="
  let source ← parse ("---- MODULE Decoy ----\nQ == INSTANCE Sequences\n" ++
    "Joined == Q!\\o(<<1>>, <<2>>)\nSliced == Q!SubSeq(<<1>>, 1, 1)\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Sequences", decoyId)]
  let some host := checked.registry.moduleAt root | throwError "missing decoy caller"
  unless host.instances.all (·.target == decoyId) do
    throwError "the decoy instance did not target its own identity"
  quoteTerm (← lower checked name)

end

private def joined : Expr := by_elab emit "Joined"
private def emptyLeft : Expr := by_elab emit "EmptyLeft"
private def emptyRight : Expr := by_elab emit "EmptyRight"
private def grouped : Expr := by_elab emit "Grouped"
private def middle : Expr := by_elab emit "Middle"
private def whole : Expr := by_elab emit "Whole"
private def single : Expr := by_elab emit "Single"
private def emptyFirst : Expr := by_elab emit "EmptyFirst"
private def emptyLast : Expr := by_elab emit "EmptyLast"
private def crossed : Expr := by_elab emit "Crossed"
private def adjacent : Expr := by_elab emit "Adjacent"
private def spanning : Expr := by_elab emit "Spanning"
private def emptyNonSequence : Expr := by_elab emit "EmptyNonSequence"
private def belowDomain : Expr := by_elab emit "BelowDomain"
private def aboveDomain : Expr := by_elab emit "AboveDomain"
private def nonSequence : Expr := by_elab emit "NonSequence"
private def stateSplit : Expr := by_elab emit "StateSplit"
private def decoyJoined : Expr := by_elab emitDecoy "Joined"
private def decoySliced : Expr := by_elab emitDecoy "Sliced"
private def qualifiedMiddle : Expr := by_elab emitQualified "Middle"
private def qualifiedJoined : Expr := by_elab emitQualified "Joined"
private def qualifiedSpanning : Expr := by_elab emitQualified "Spanning"
private def qualifiedShadowed : Expr := by_elab emitQualified "Shadowed"
private def qualifiedEmptyNonSequence : Expr := by_elab emitQualified "EmptyNonSequence"
private def qualifiedStateSplit : Expr := by_elab emitQualified "StateSplit"
private def qualifiedDecoyJoined : Expr := by_elab emitQualifiedDecoy "Joined"
private def qualifiedDecoySliced : Expr := by_elab emitQualifiedDecoy "Sliced"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

private noncomputable abbrev int (n : Int) : Value.{u} := .integer n

private noncomputable def ints (ns : List Int) : Value.{u} := .tuple (ns.map int)

private noncomputable abbrev E (term : Expr) : Value.{u} :=
  eval policy collection valuation term (fun _ => .set .empty)

private theorem denotes_numeral (n : Nat) :
    Denotes policy collection valuation (.numeral n) (int n) := fun _ => rfl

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

/-! ### Concatenation -/

private theorem denotes_s : Denotes policy collection valuation
    (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) (ints [10, 20, 30]) :=
  denotes_ints policy collection valuation [10, 20, 30]

private theorem denotes_t : Denotes policy collection valuation
    (.tuple rfl [.numeral 40, .numeral 50]) (ints [40, 50]) :=
  denotes_ints policy collection valuation [40, 50]

/-- `S \o T = <<10, 20, 30, 40, 50>>`, `<< >> \o T = T`, `S \o << >> = S` and
`(S \o T) \o <<60>> = S \o (T \o <<60>>)`. -/
private theorem parsed_concat :
    E policy collection valuation joined = .boolean true ∧
    E policy collection valuation emptyLeft = .boolean true ∧
    E policy collection valuation emptyRight = .boolean true ∧
    E policy collection valuation grouped = .boolean true := by
  have s := denotes_s policy collection valuation
  have t := denotes_t policy collection valuation
  have e := denotes_ints policy collection valuation []
  have sixty := denotes_ints policy collection valuation [60]
  have st := fun {key a b c d : Nat} => denotes_concatTerm_tuple (key := key) (a := a) (b := b) (c := c)
    (d := d) policy collection valuation s s s s t t
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation st (denotes_ints policy collection valuation
      [10, 20, 30, 40, 50]) _).trans (ofProp_true rfl)
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation e e e e t t) t _).trans (ofProp_true rfl)
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation s s s s e e) s _).trans (ofProp_true rfl)
  · have t60 := fun {key a b c d : Nat} => denotes_concatTerm_tuple (key := key) (a := a) (b := b)
      (c := c) (d := d) policy collection valuation t t t t sixty sixty
    exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation st st st st sixty sixty)
      (denotes_concatTerm_tuple policy collection valuation s s s s t60 t60) _).trans
      (ofProp_true rfl)

/-! ### SubSeq -/

private theorem slice {ns : List Int} {m n : Int} {result : List Int} (lo : 1 ≤ m)
    (hi : n ≤ ns.length) (ordered : m ≤ n + 1)
    (h : (ns.drop (m - 1).toNat).take (n + 1 - m).toNat = result) :
    Value.subSeq policy.numeric (ints.{u} ns) m n = ints result := by
  rw [ints, Value.subSeq_tuple _ _ lo (by simpa using hi) ordered, ← h]
  simp [ints, List.map_drop, List.map_take]

private theorem denotes_subSeq_s {key : Nat} {m n : Nat} {m₁ n' m₂ : Expr}
    (h₁ : m₁ = .numeral m) (h₂ : n' = .numeral n) (h₃ : m₂ = .numeral m) :
    Denotes policy collection valuation
      (subSeqTerm key (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) m₁ n' m₂)
      (Value.subSeq policy.numeric (ints [10, 20, 30]) m n) := by
  subst h₁ h₂ h₃
  exact denotes_subSeqTerm policy collection valuation (denotes_s policy collection valuation)
    (denotes_numeral policy collection valuation m) (denotes_numeral policy collection valuation n)
    (denotes_numeral policy collection valuation m)

/-- `SubSeq(S, 2, 3) = <<20, 30>>`, `SubSeq(S, 1, 3) = S` and `SubSeq(S, 2, 2) = <<20>>`. -/
private theorem parsed_slices :
    E policy collection valuation middle = .boolean true ∧
    E policy collection valuation whole = .boolean true ∧
    E policy collection valuation single = .boolean true := by
  refine ⟨?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      (denotes_ints policy collection valuation [20, 30]) _).trans
      (ofProp_true (slice policy (by omega) (by simp) (by omega) rfl))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      (denotes_s policy collection valuation) _).trans
      (ofProp_true (slice policy (by omega) (by simp) (by omega) rfl))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      (denotes_ints policy collection valuation [20]) _).trans
      (ofProp_true (slice policy (by omega) (by simp) (by omega) rfl))

/-- `SubSeq(S, 1, 0)`, `SubSeq(S, 4, 3)` and `SubSeq(S, 3, 1)` are `<< >>`, and so
is `SubSeq(TRUE, 2, 1)`: no position of the first operand is read. -/
private theorem parsed_empty :
    E policy collection valuation emptyFirst = .boolean true ∧
    E policy collection valuation emptyLast = .boolean true ∧
    E policy collection valuation crossed = .boolean true ∧
    E policy collection valuation emptyNonSequence = .boolean true := by
  have e := denotes_ints policy collection valuation []
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      e _).trans (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      e _).trans (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      e _).trans (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))
  · exact (eval_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation (v := .boolean true) (fun _ => rfl)
        (denotes_numeral policy collection valuation 2) (denotes_numeral policy collection valuation 1)
        (denotes_numeral policy collection valuation 2)) e _).trans
      (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))

/-- `SubSeq(S, 1, 1) \o SubSeq(S, 2, 3) = S` and `SubSeq(S \o T, 3, 4) = <<30, 40>>`. -/
private theorem parsed_composed :
    E policy collection valuation adjacent = .boolean true ∧
    E policy collection valuation spanning = .boolean true := by
  have s := denotes_s policy collection valuation
  have t := denotes_t policy collection valuation
  have first := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeq_s policy collection valuation (key := key) (m := 1) (n := 1) rfl rfl rfl)
    (slice policy (result := [10]) (by omega) (by simp) (by omega) rfl)
  have rest := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeq_s policy collection valuation (key := key) (m := 2) (n := 3) rfl rfl rfl)
    (slice policy (result := [20, 30]) (by omega) (by simp) (by omega) rfl)
  refine ⟨?_, ?_⟩
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation first first first first rest rest) s _).trans
      (ofProp_true (by simp [ints]))
  · have st := fun {key a b c d : Nat} => denotes_concatTerm_tuple (key := key) (a := a) (b := b)
      (c := c) (d := d) policy collection valuation s s s s t t
    exact (eval_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation st (denotes_numeral policy collection valuation 3)
        (denotes_numeral policy collection valuation 4) (denotes_numeral policy collection valuation 3))
      (denotes_ints policy collection valuation [30, 40]) _).trans
      (ofProp_true (slice policy (ns := [10, 20, 30, 40, 50]) (by omega) (by simp) (by omega) rfl))

/-! ### Out-of-domain operands -/

/-- `SubSeq(S, 0, 1)` and `SubSeq(S, 3, 4)` keep the reference length and read
`S[0]` and `S[4]` through the fixed application policy. -/
private theorem parsed_out_of_domain (outer : Unspecified.{u}) :
    E policy collection valuation belowDomain = Value.subSeq policy.numeric (ints [10, 20, 30]) 0 1 ∧
    Value.apply outer (E policy collection valuation belowDomain) (int 1) =
      policy.numeric .apply [ints [10, 20, 30], int 0] ∧
    Value.apply outer (E policy collection valuation belowDomain) (int 2) = int 10 ∧
    E policy collection valuation aboveDomain = Value.subSeq policy.numeric (ints [10, 20, 30]) 3 4 ∧
    Value.apply outer (E policy collection valuation aboveDomain) (int 1) = int 30 ∧
    Value.apply outer (E policy collection valuation aboveDomain) (int 2) =
      policy.numeric .apply [ints [10, 20, 30], int 4] := by
  have below := denotes_subSeq_s policy collection valuation (key := 0) (m := 0) (n := 1) rfl rfl rfl
  have above := denotes_subSeq_s policy collection valuation (key := 0) (m := 3) (n := 4) rfl rfl rfl
  change Denotes policy collection valuation belowDomain _ at below
  change Denotes policy collection valuation aboveDomain _ at above
  have lookup {i : Int} (lo : 1 ≤ i) (hi : i ≤ 3) :
      Value.apply policy.numeric (ints [10, 20, 30]) (int i) = ([10, 20, 30].map int)[(i - 1).toNat]'(by
        simp; omega) :=
    Value.apply_tuple_of_mem _ _ lo (by simpa using hi)
  have hb : E policy collection valuation belowDomain =
      Value.subSeq policy.numeric (ints [10, 20, 30]) 0 1 := below _
  have ha : E policy collection valuation aboveDomain =
      Value.subSeq policy.numeric (ints [10, 20, 30]) 3 4 := above _
  refine ⟨hb, ?_, ?_, ha, ?_, ?_⟩
  · rw [hb, ints, Value.apply_subSeq_outside _ _ _ (i := 1) (by omega) (by omega) (by simp)]
    rfl
  · rw [hb, Value.apply_subSeq _ _ _ (by omega) (by omega)]
    exact lookup (i := 1) (by omega) (by omega)
  · rw [ha, Value.apply_subSeq _ _ _ (by omega) (by omega)]
    exact lookup (i := 3) (by omega) (by omega)
  · rw [ha, ints, Value.apply_subSeq_outside _ _ _ (i := 2) (by omega) (by omega) (by simp)]
    rfl

/-- An expanded `s \o t` whose constructor bound is not a set reaches the
fixed collection policy with that bound. -/
private theorem eval_concatTerm_invalid {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ s) (k₁ : Denotes policy collection valuation t₁ t)
    (invalid : (Value.interval policy.numeric (int 1) (Value.add policy.numeric
      (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t))).asSet =
        none) (w : Nat → Value.{u}) :
    eval policy collection valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄) w =
      collection (.function (Value.interval policy.numeric (int 1) (Value.add policy.numeric
        (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t)))) := by
  have bound : eval policy collection valuation
      (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w =
      Value.interval policy.numeric (int 1) (Value.add policy.numeric
        (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t)) := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [plusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply,
      eval_lenTerm policy collection valuation a h₁, eval_lenTerm policy collection valuation b k₁]
    rfl
  change (policy.collectionOperations collection).function
    (eval policy collection valuation (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w)
    _ = _
  rw [bound]
  simp [Tagged.Policy.collectionOperations, invalid]

/-- `S \o TRUE`: with policies whose results on `TRUE` are not sets or integers,
`Len(TRUE)` is the no-witness choice and the constructor bound reaches the
fixed collection policy. -/
private theorem parsed_nonsequence
    (hd : (policy.numeric .domain [.boolean true]).asSet = none)
    (ha : (policy.numeric .add [int 3, policy.choice.noWitness]).asInt = none)
    (hn : policy.choice.noWitness.asInt = none)
    (hi : (policy.numeric .interval [int 1, policy.numeric .add [int 3, policy.choice.noWitness]]).asSet =
      none) :
    E policy collection valuation nonSequence = collection (.function
      (policy.numeric .interval [int 1, policy.numeric .add [int 3, policy.choice.noWitness]])) := by
  have lenTrue : Value.lenChoice policy.numeric policy.choice (.boolean true) = policy.choice.noWitness :=
    Value.lenChoice_of_no_length _ _ fun n h => by
      rw [Value.domain_nonfunction _ (Value.asFunction_boolean true), Value.interval_integer] at h
      simp [h] at hd
  have lenS : Value.lenChoice policy.numeric policy.choice (ints [10, 20, 30]) = int 3 :=
    Value.lenChoice_tuple _ _ _
  have value : Value.interval policy.numeric (int 1) (Value.add policy.numeric
      (Value.lenChoice policy.numeric policy.choice (ints [10, 20, 30]))
      (Value.lenChoice policy.numeric policy.choice (.boolean true))) =
      policy.numeric .interval [int 1, policy.numeric .add [int 3, policy.choice.noWitness]] := by
    rw [lenS, lenTrue]
    simp [Value.add, Value.interval, hn, ha]
  rw [← value]
  exact eval_concatTerm_invalid policy collection valuation (denotes_s policy collection valuation)
    (fun _ => rfl) (value ▸ hi) _

/-! ### A state-level split -/

private def xId : BindingId := .declared ⟨"fixture/SlicesSource", [.unit 18, .member 0]⟩

/-- `SubSeq(x, 1, 1) \o SubSeq(x, 2, Len(x)) = x` in every state whose `x` is a
nonempty sequence. -/
private theorem parsed_state_split (xs : List Value.{u}) (nonempty : xs ≠ [])
    (state : valuation.flexible xId = .tuple xs) :
    E policy collection valuation stateSplit = .boolean true := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple xs) := fun _ => state
  have len : Denotes policy collection valuation (lenTerm 0 (.flexible xId)) (.integer xs.length) :=
    fun w => (eval_lenTerm policy collection valuation 0 x w).trans (Value.lenChoice_tuple _ _ _)
  have one : 1 ≤ xs.length := List.length_pos_iff.mpr nonempty
  have first := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) x (denotes_numeral policy collection valuation 1)
      (denotes_numeral policy collection valuation 1) (denotes_numeral policy collection valuation 1))
    (Value.subSeq_prefix _ xs one)
  have rest := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) x
      (denotes_numeral policy collection valuation 2) len (denotes_numeral policy collection valuation 2))
    (Value.subSeq_suffix _ xs one)
  exact (eval_eq policy collection valuation
    (denotes_concatTerm_tuple policy collection valuation first first first first rest rest) x _).trans
    (ofProp_true (by rw [List.take_append_drop]))

/-! ### Wrong origin -/

private theorem wrong_origin :
    E policy collection valuation decoyJoined = .integer 5 ∧
    E policy collection valuation decoySliced = .integer 7 := ⟨rfl, rfl⟩

/-! ### Qualified calls

The qualified fixture's `S` and `T` have the same bodies as the unqualified
fixture's, so the checked lowering of each qualified call is the same term as
the unqualified one: the member's home body, with the caller's actuals. -/

/-- `Q!SubSeq`, `Q!\o` and their nesting lower to the unqualified expansions. -/
private theorem qualified_eq_unqualified :
    qualifiedMiddle = middle ∧ qualifiedJoined = joined ∧ qualifiedSpanning = spanning ∧
    qualifiedEmptyNonSequence = emptyNonSequence := ⟨rfl, rfl, rfl, rfl⟩

private theorem parsed_qualified :
    E policy collection valuation qualifiedMiddle = .boolean true ∧
    E policy collection valuation qualifiedJoined = .boolean true ∧
    E policy collection valuation qualifiedSpanning = .boolean true ∧
    E policy collection valuation qualifiedEmptyNonSequence = .boolean true := by
  obtain ⟨m, j, s, e⟩ := qualified_eq_unqualified
  rw [m, j, s, e]
  exact ⟨(parsed_slices policy collection valuation).1, (parsed_concat policy collection valuation).1,
    (parsed_composed policy collection valuation).2, (parsed_empty policy collection valuation).2.2.2⟩

/-- `Q!SubSeq(<<s, i, m>>, m, n) = <<i, m>>`, where the caller's `s`, `i`, `m`
and `n` are spelled like the pinned formals and binder. The actuals keep the
caller's bindings and the pinned binder `i` captures none of them. -/
private theorem parsed_qualified_shadowed :
    E policy collection valuation qualifiedShadowed = .boolean true := by
  have source : Denotes policy collection valuation
      (.tuple rfl [.tuple rfl [.numeral 1], .numeral 4, .numeral 2])
      (.tuple [ints [1], int 4, int 2]) := fun _ => rfl
  have slice : Value.subSeq policy.numeric (.tuple [ints.{u} [1], int 4, int 2]) 2 3 = ints [4, 2] := by
    rw [Value.subSeq_tuple _ _ (by omega) (by simp) (by omega)]
    rfl
  exact (eval_eq policy collection valuation
    (denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation source (denotes_numeral policy collection valuation 2)
        (denotes_numeral policy collection valuation 3) (denotes_numeral policy collection valuation 2))
      slice)
    (denotes_ints policy collection valuation [4, 2]) _).trans (ofProp_true rfl)

private def qualifiedX : BindingId := .declared ⟨"fixture/SlicesSource", [.unit 12, .member 0]⟩

/-- `Q!\o(Q!SubSeq(x, 1, 1), Q!SubSeq(x, 2, Q!Len(x))) = x` in every state
whose `x` is a nonempty sequence. -/
private theorem parsed_qualified_state_split (xs : List Value.{u}) (nonempty : xs ≠ [])
    (state : valuation.flexible qualifiedX = .tuple xs) :
    E policy collection valuation qualifiedStateSplit = .boolean true := by
  have x : Denotes policy collection valuation (.flexible qualifiedX) (.tuple xs) := fun _ => state
  have len : Denotes policy collection valuation (lenTerm 0 (.flexible qualifiedX)) (.integer xs.length) :=
    fun w => (eval_lenTerm policy collection valuation 0 x w).trans (Value.lenChoice_tuple _ _ _)
  have one : 1 ≤ xs.length := List.length_pos_iff.mpr nonempty
  have first := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) x (denotes_numeral policy collection valuation 1)
      (denotes_numeral policy collection valuation 1) (denotes_numeral policy collection valuation 1))
    (Value.subSeq_prefix _ xs one)
  have rest := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) x
      (denotes_numeral policy collection valuation 2) len (denotes_numeral policy collection valuation 2))
    (Value.subSeq_suffix _ xs one)
  exact (eval_eq policy collection valuation
    (denotes_concatTerm_tuple policy collection valuation first first first first rest rest) x _).trans
    (ofProp_true (by rw [List.take_append_drop]))

/-- A named instance of a decoy `Sequences` identity expands the decoy's bodies. -/
private theorem qualified_wrong_origin :
    E policy collection valuation qualifiedDecoyJoined = .integer 5 ∧
    E policy collection valuation qualifiedDecoySliced = .integer 7 := ⟨rfl, rfl⟩

open Lean in
run_cmd do
  let declarations := [``parsed_concat, ``parsed_slices, ``parsed_empty, ``parsed_composed,
    ``parsed_out_of_domain, ``parsed_nonsequence, ``parsed_state_split, ``wrong_origin,
    ``qualified_eq_unqualified, ``parsed_qualified, ``parsed_qualified_shadowed,
    ``parsed_qualified_state_split, ``qualified_wrong_origin,
    ``eval_lenTerm, ``eval_concatTerm, ``denotes_concatTerm_tuple, ``eval_subSeqTerm,
    ``denotes_subSeqTerm, ``Value.lenChoice_tuple, ``Value.lenChoice_of_no_length,
    ``Value.concatBody_tuple, ``Value.subSeq_of_lt, ``Value.apply_subSeq, ``Value.apply_subSeq_outside,
    ``Value.subSeq_tuple, ``Value.subSeq_prefix, ``Value.subSeq_suffix, ``Value.subSeq_whole,
    ``Value.concatBody_subSeq_adjacent]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Sequences \\o and SubSeq source equations, qualified calls, reusable laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.SequenceSlicesSource
