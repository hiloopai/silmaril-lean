module

import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! `SelectSeq` calls whose operand composes the mixed profile's pinned `\o`,
`SubSeq`, `Len`, `Append`, `Head` and `Tail`, checked by
`Sequences.SelectSeq.checkMixed` from the parsed fixture. The operand and
actual are lowered with the mixed profile's Naturals signature and resolver.

The stub controls check, on `Fixtures/SelectSeqStubs.tla`, that the
empty-signature `Sequences.SelectSeq.check` rejects every parsed Naturals tool
stub it reaches, by binding identity, and still accepts equality-only calls and
a caller's own `>`. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.SequenceSelectSeqSource

open Resolution Data.Tagged Sequences.Slices
open Sequences.SelectSeq (MixedCall checkMixed check)

private meta abbrev root : ModuleId := "fixture/SelectSeqSource"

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

private def fixture : TermElabM Surface.Module := parse (include_str "Fixtures/SelectSeqSource.tla")

private def unitOf (checked : Checked) (name : String) : TermElabM Nat := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  let .declared ⟨_, [.unit unit]⟩ := binding.id | throwError "{name} is not a top-level definition"
  return unit

private def callOf (checked : Checked) (name : String) : TermElabM (Except Sequences.SelectSeq.Diagnostic MixedCall) := do
  return checkMixed checked (← unitOf checked name) 64

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private partial def quoteTerm (term : Term Sequences.Slices.signature .collections) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``Sequences.Slices.signature) (mkConst ``Fragment.collections)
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
      (← Meta.mkEq (mkApp (mkConst ``Sequences.Slices.signature) (toExpr id)) (← Meta.mkAppM ``Option.some #[toExpr arity]))
    return node ``Term.external #[toExpr id, toExpr arity, admitted, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

/-- Reify an accepted call. The scope proofs are rechecked by the kernel. -/
private def quoteCall (call : MixedCall) : TermElabM Lean.Expr := do
  let scope ← Meta.mkEqRefl (toExpr true)
  return mkAppN (mkConst ``Sequences.SelectSeq.MixedCall.mk) #[toExpr call.site, ← quoteTerm call.input,
    toExpr call.elementSlot, ← quoteTerm call.test, scope, scope]

private def emit (name : String) (source : TermElabM Surface.Module := fixture) :
    TermElabM Lean.Expr := do
  let checked ← resolveFixture (← source)
  match ← callOf checked name with
  | .ok call =>
    let unit ← unitOf checked name
    let path := if name == "TailSelect" then [.unit unit, .body, .body] else [.unit unit, .body]
    unless call.site == ⟨root, path⟩ do throwError "{name}: wrong SelectSeq call site"
    quoteCall call
  | .error error => throwError "{name}: {reprStr error}"

private def pinned (unit : Nat) : BindingId := .declared ⟨Sequences.sequencesId, [.unit unit]⟩

private def stub (unit : Nat) : BindingId := .declared ⟨Sequences.naturalsId, [.unit unit]⟩

private def stubsFixture : TermElabM Surface.Module := parse (include_str "Fixtures/SelectSeqStubs.tla")

/-- The empty-signature `check` on a root definition, resolved as `resolveFixture` does. -/
private def legacyOf (source : Surface.Module) (name : String) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM (Except Sequences.SelectSeq.Diagnostic Sequences.SelectSeq.CheckedCall) := do
  let unit ← unitOf (← resolveFixture source sources links) name
  let pinned ← standards
  return check pinned.naturals pinned.sequences ((root, .parsed source links) :: sources) root unit 64

private def expectStub (source : Surface.Module) (name : String) (expected : BindingId) :
    TermElabM Unit := do
  match ← legacyOf source name with
  | .error (.toolStub _ rejected) =>
    unless rejected == expected do throwError "{name} rejected {reprStr rejected}"
  | .error error => throwError "{name} failed with {reprStr error}"
  | .ok call => throwError "{name} expanded a Naturals stub: {reprStr call.test}"

/-- An accepted legacy call whose actual is `e = 25` at the element slot. -/
private def expectEquality (result : Except Sequences.SelectSeq.Diagnostic Sequences.SelectSeq.CheckedCall)
    (name : String) : TermElabM Sequences.SelectSeq.CheckedCall := do
  match result with
  | .ok call =>
    let .eq false (.witness slot) (.numeral 25) := call.test
      | throwError "{name}: unexpected predicate {reprStr call.test}"
    unless slot == call.elementSlot do throwError "{name}: predicate ignores the element"
    return call
  | .error error => throwError "{name} was rejected: {reprStr error}"

private def expectLowering (checked : Checked) (name : String) (expected : BindingId) :
    TermElabM Unit := do
  match ← callOf checked name with
  | .error (.lowering ⟨_, .missingPrimitive rejected⟩)
  | .error (.lowering ⟨_, .unsupportedPrimitiveSignature rejected⟩) =>
    unless rejected == expected do throwError "{name} rejected {reprStr rejected}"
  | .error error => throwError "{name} failed with {reprStr error}"
  | .ok _ => throwError "{name} was accepted"

-- Origin, withheld declarations, endpoint shape, malformed and unsupported controls.
run_cmd Elab.Command.liftTermElabM do
  let checked ← resolveFixture (← fixture)
  -- Both prior profiles still withhold SelectSeq when it occurs in a lowered expression.
  for profile in [Profile.slices, Profile.mixed] do
    let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident "SliceSelect"))
      | throwError "missing SliceSelect"
    match checked.lowerState 64 binding.id profile with
    | .error (.lowering ⟨_, .unsupportedPrimitiveSignature rejected⟩) =>
      unless rejected == pinned 8 do throwError "lowerState rejected {reprStr rejected}"
    | _ => throwError "lowerState accepted SelectSeq in profile {reprStr profile}"
  -- The predicate's Naturals call is the parsed `>` primitive. The empty-signature
  -- adapter rejects the same call at the pinned stub instead of expanding
  -- `a > b == a = b`; the stub controls below cover it in detail.
  let .ok call ← callOf checked "SliceSelect" | throwError "SliceSelect was rejected"
  let .external gt 2 _ [.witness slot, .numeral 25] := call.test
    | throwError "unexpected mixed predicate {reprStr call.test}"
  unless gt == .declared ⟨Sequences.naturalsId, [.unit 6]⟩ && slot == call.elementSlot do
    throwError "the mixed predicate did not call the Naturals > primitive"
  let gt := stub 6
  let pinnedStandards ← standards
  let adapterSource ← parse ("---- MODULE Adapter ----\nEXTENDS Naturals, Sequences\n" ++
    "Out == SelectSeq(<<10, 20, 30>>, LAMBDA e : e > 25)\n====")
  match check pinnedStandards.naturals pinnedStandards.sequences
      [(root, .parsed adapterSource imports)] root 0 64 with
  | .error (.toolStub _ stub) =>
    unless stub == gt do throwError "adapter rejected {reprStr stub}"
  | .error error => throwError "adapter: {reprStr error}"
  | .ok adapter => throwError "adapter expanded the > stub to {reprStr adapter.test}"
  -- A module named Sequences under another identity does not supply SelectSeq.
  let decoyId : ModuleId := "fixture/decoy/Sequences"
  let decoy ← parse "---- MODULE Sequences ----\nSelectSeq(s, Test(_)) == << >>\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Sequences\n" ++
    "Out == SelectSeq(<<TRUE>>, LAMBDA e : e)\n====")
  let decoyChecked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Sequences", decoyId)]
  let .error (.wrongOrigin _ origin) ← callOf decoyChecked "Out"
    | throwError "a decoy SelectSeq was accepted"
  unless origin == .declared ⟨decoyId, [.unit 0]⟩ do throwError "unexpected decoy origin"
  -- A root declaration named SelectSeq is not the pinned operator.
  let own ← parse ("---- MODULE Own ----\nEXTENDS Naturals\nSelectSeq(s, Test(_)) == << >>\n" ++
    "Out == SelectSeq(<<TRUE>>, LAMBDA e : e)\n====")
  let .error (.wrongOrigin ..) ← callOf (← resolveFixture own) "Out"
    | throwError "a root SelectSeq was accepted"
  -- Withheld declarations and unadmitted Naturals stubs fail at their pinned IDs.
  let withheld ← parse ("---- MODULE Withheld ----\nEXTENDS Naturals, Sequences\n" ++
    "Big(e) == e > 25\nNested == SelectSeq(SelectSeq(<<10>>, Big), Big)\n" ++
    "Sets == SelectSeq(Seq({1}), Big)\nTimes == SelectSeq(<<10>>, LAMBDA e : e * 2 > 25)\n" ++
    "Decimal == SelectSeq(<<10>>, LAMBDA e : e = 1.0)\n" ++
    "Outer == Tail(SelectSeq(<<10>>, Big))\n" ++
    "VARIABLE x\nPrimed == SelectSeq(x, LAMBDA e : e = x')\n====")
  let withheldChecked ← resolveFixture withheld
  expectLowering withheldChecked "Nested" (pinned 8)
  expectLowering withheldChecked "Sets" (pinned 1)
  expectLowering withheldChecked "Times" (.declared ⟨Sequences.naturalsId, [.unit 3]⟩)
  let .error (.lowering ⟨_, .unsupported .literal⟩) ← callOf withheldChecked "Decimal"
    | throwError "an unsupported predicate literal was accepted"
  -- Only an endpoint call is admitted: SelectSeq under another operator is not.
  let .error (.expectedCall _) ← callOf withheldChecked "Outer"
    | throwError "a SelectSeq under Tail was accepted as an endpoint"
  let .error (.notClosedState _) ← callOf withheldChecked "Primed"
    | throwError "a primed predicate was accepted"
  -- The resolver rejects malformed calls before lowering, as pinned SANY does.
  let resolveBad := fun (text : String) => do
    let bad ← parse ("---- MODULE Bad ----\nEXTENDS Naturals, Sequences\n" ++ text ++ "====")
    return resolve (← standards) [(root, .parsed bad imports)] root
  let .error ⟨_, .expectedOperatorArgument 1⟩ ← resolveBad "Out == SelectSeq(<<1>>, <<TRUE>>)\n"
    | throwError "the resolver accepted an expression actual"
  let .error ⟨_, .operatorArgumentMismatch 1 _⟩ ←
      resolveBad "Two(a, b) == a = b\nOut == SelectSeq(<<1>>, Two)\n"
    | throwError "the resolver accepted a binary actual"
  let .error ⟨_, .arityMismatch _ 2 1⟩ ← resolveBad "Out == SelectSeq(<<1>>)\n"
    | throwError "the resolver accepted a one-argument call"
  logInfo ("Mixed SelectSeq origin, withheld declarations, endpoint shape, predicate primitive " ++
    "and malformed-actual controls passed")

-- The empty-signature `check` never expands a parsed Naturals tool stub. It
-- rejects a stub by binding identity, reached directly or transitively, in the
-- operand or the actual, and keeps calls that need no Naturals declaration.
run_cmd Elab.Command.liftTermElabM do
  let stubs ← stubsFixture
  -- Equality-only calls are unchanged: literals, `=` and the pinned `Head`, whose body uses no stub.
  let equal ← expectEquality (← legacyOf stubs "Equal") "Equal"
  let .tuple _ [.numeral 10, .numeral 25, .numeral 30, .numeral 25] := equal.input
    | throwError "Equal: unexpected operand {reprStr equal.input}"
  let .ok headed ← legacyOf stubs "Headed" | throwError "Headed was rejected"
  let .eq false (.witness slot) (.index _ (.tuple _ [.numeral 25]) (.numeral 1)) := headed.test
    | throwError "Headed: unexpected predicate {reprStr headed.test}"
  unless slot == headed.elementSlot do throwError "Headed: predicate ignores the element"
  -- The previous behavior lowered `e > 25` to `e = 25` from `a > b == a = b`.
  expectStub stubs "Direct" (stub 6)
  -- Through the caller's `Big(e) == e > 25`.
  expectStub stubs "Named" (stub 6)
  -- In the operand: `10 + 15` would expand `a + b == {a, b}`.
  expectStub stubs "Sum" (stub 1)
  -- Through the pinned `Tail` body: its bound's `Len` reaches `Nat` first.
  expectStub stubs "Through" (stub 0)
  -- `*`, which the mixed profile does not admit either.
  expectStub stubs "Product" (stub 3)
  -- The mixed call keeps the same comparisons and sums as Naturals primitives.
  let checked ← resolveFixture stubs
  for name in ["Equal", "Headed", "Direct", "Named", "Sum", "Through"] do
    let .ok _ ← callOf checked name | throwError "checkMixed rejected {name}"
  expectLowering checked "Product" (stub 3)
  -- A caller's own `>` is not a stub: it expands from the caller's body.
  let own ← parse (include_str "Fixtures/SelectSeqOwnGt.tla")
  let _ ← expectEquality (← legacyOf own "Own" [] [("Sequences", Sequences.sequencesId)]) "Own"
  -- Neither is a decoy module named Naturals under another identity.
  let decoyId : ModuleId := "fixture/decoy/Naturals"
  let decoy ← parse "---- MODULE Naturals ----\na > b == a = b\n===="
  let decoyRoot ← parse ("---- MODULE DecoyNaturals ----\nEXTENDS Naturals, Sequences\n" ++
    "Out == SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)\n====")
  let _ ← expectEquality (← legacyOf decoyRoot "Out" [(decoyId, .parsed decoy [])]
    [("Naturals", decoyId), ("Sequences", Sequences.sequencesId)]) "decoy Naturals"
  -- A qualified stub through a named INSTANCE of the attested Naturals stays
  -- outside the legacy profile; an unnamed INSTANCE reaches the stub itself.
  let instanced ← parse ("---- MODULE Instanced ----\nEXTENDS Sequences\nN == INSTANCE Naturals\n" ++
    "Out == SelectSeq(<<10, 25, 30>>, LAMBDA e : N!>(e, 25))\n====")
  let .error (.lowering ⟨_, .unsupported .proofOrQualifiedReference⟩) ← legacyOf instanced "Out"
    | throwError "a qualified Naturals stub was not rejected as qualified"
  let unnamed ← parse ("---- MODULE Unnamed ----\nEXTENDS Sequences\nINSTANCE Naturals\n" ++
    "Out == SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)\n====")
  let .error (.toolStub _ rejected) ← legacyOf unnamed "Out" [] imports
    | throwError "an unnamed INSTANCE expanded the > stub"
  unless rejected == stub 6 do throwError "the unnamed INSTANCE rejected {reprStr rejected}"
  logInfo ("Legacy SelectSeq stub rejection, equality compatibility and caller/decoy " ++
    "controls passed")

end

private def sliceSelect : MixedCall := by_elab emit "SliceSelect"
private def appendSelect : MixedCall := by_elab emit "AppendSelect"
private def tailSelect : MixedCall := by_elab emit "TailSelect"
private def qualifiedSelect : MixedCall := by_elab emit "QualifiedSelect"
private def emptyWindow : MixedCall := by_elab emit "EmptyWindow"
private def notSequence : MixedCall := by_elab emit "NotSequence"
private def nonBoolean : MixedCall := by_elab emit "NonBoolean"
private def dropped : MixedCall := by_elab emit "Dropped"
private def window : MixedCall := by_elab emit "Window"
private def directSelect : MixedCall := by_elab emit "Direct" stubsFixture

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

private noncomputable abbrev int (n : Int) : Value.{u} := .integer n

private noncomputable def ints (ns : List Int) : Value.{u} := .tuple (ns.map int)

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

/-! ### Predicates -/

private def gtTerm (a b : Expr) : Expr :=
  numeric 6 .gt (by simp [Sequences.parsedNumericAt, Sequences.naturalsId, Sequences.revision, List.lookup])
    [a, b]

private def ltTerm (a b : Expr) : Expr :=
  numeric 5 .lt (by simp [Sequences.parsedNumericAt, Sequences.naturalsId, Sequences.revision, List.lookup])
    [a, b]

/-- The tagged `<` is a Boolean for every pair of operands. -/
private noncomputable def below (bound : Int) (x : Value.{u}) : Bool :=
  (Value.lt policy.numeric (.integer bound) x).asBool.getD false

private theorem lt_eq_below (bound : Int) (x : Value.{u}) :
    Value.lt policy.numeric (.integer bound) x = .boolean (below policy bound x) := by
  unfold below Value.lt Value.ofProp
  rw [Value.asBool_boolean]
  rfl

private theorem below_integer (bound n : Int) : below.{u} policy bound (.integer n) = decide (bound < n) := by
  have h := Value.lt_integer policy.numeric bound n
  rw [lt_eq_below, Value.isTrue_boolean] at h
  exact Bool.eq_iff_iff.mpr (h.trans decide_eq_true_iff.symm)

private theorem eval_witness (k : Nat) (x : Value.{u}) :
    eval policy collection valuation (.witness k) (fun slot => if slot = k then x else .set .empty) = x := by
  simp [eval, Term.eval]

/-- `e > n` at the element slot is `n < e`. -/
private theorem eval_gt_witness (k n : Nat) (x : Value.{u}) :
    eval policy collection valuation (gtTerm (.witness k) (.numeral n))
      (fun slot => if slot = k then x else .set .empty) = .boolean (below policy n x) := by
  rw [gtTerm, eval_numeric]
  simp only [List.map_cons, List.map_nil, Tagged.Policy.gt_apply, eval_witness]
  exact lt_eq_below policy n x

open Classical in
/-- `e # v` at the element slot. -/
private theorem eval_ne_witness (k : Nat) {term : Expr} {v : Value.{u}}
    (h : Denotes policy collection valuation term v) (x : Value.{u}) :
    eval policy collection valuation (.eq true (.witness k) term)
      (fun slot => if slot = k then x else .set .empty) = .boolean (decide (x ≠ v)) := by
  have hw := eval_witness policy collection valuation k x
  change policy.booleans.ofProp (if true = true then
    ¬ (eval policy collection valuation (.witness k) _ = eval policy collection valuation term _)
    else _) = _
  rw [hw, h, ite_eq_left rfl, Tagged.Policy.ofProp_eq, Value.ofProp]
  exact congrArg Value.boolean (decide_eq_decide.mpr Iff.rfl)

/-- No entry of `<< >>` is tested. -/
private theorem nil_test (test : Value.{u} → Value.{u}) :
    ∀ x ∈ ([] : List Value.{u}), test x = .boolean ((fun _ => false) x) := fun _ h => nomatch h

/-! ### Constant compositions -/

/-- `SelectSeq(SubSeq(S \o T, 2, 4), LAMBDA e : e > 25) = <<30, 40>>`: the
operand is the nested slice of a concatenation, and the predicate is the
parsed Naturals `>`. -/
private theorem parsed_slice_select :
    sliceSelect.eval policy collection valuation = some (ints [30, 40]) := by
  have middle : Denotes policy collection valuation sliceSelect.input (ints [20, 30, 40]) :=
    denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation (denotes_st policy collection valuation)
        (num policy collection valuation 2) (num policy collection valuation 4)
        (num policy collection valuation 2))
      (slice policy (ns := [10, 20, 30, 40, 50]) (m := 2) (n := 4) (by omega) (by simp) (by omega) rfl)
  rw [sliceSelect.eval_of_denotes policy collection valuation (below policy 25) middle
    (fun x _ => eval_gt_witness policy collection valuation 6 25 x)]
  simp [ints, below_integer]

/-- `SelectSeq(Append(S, 40), Big) = <<30, 40>>` with the named actual `Big(e) == e > 25`. -/
private theorem parsed_append_select :
    appendSelect.eval policy collection valuation = some (ints [30, 40]) := by
  have s := denotes_s policy collection valuation
  have appended : Denotes policy collection valuation appendSelect.input (ints [10, 20, 30, 40]) :=
    denotes_of_eq policy collection valuation
      (denotes_appendTerm_tuple policy collection valuation s s s s (num policy collection valuation 40)
        (num policy collection valuation 40)) (by simp [ints])
  rw [appendSelect.eval_of_denotes policy collection valuation (below policy 25) appended
    (fun x _ => eval_gt_witness policy collection valuation 5 25 x)]
  simp [ints, below_integer]

/-- `LET Bound == Head(S) IN SelectSeq(Tail(S \o T), LAMBDA e : Bound + 15 < e) = <<30, 40, 50>>`:
the predicate captures a LET definition whose body is the pinned `Head`. -/
private theorem parsed_tail_select :
    tailSelect.eval policy collection valuation = some (ints [30, 40, 50]) := by
  have st := fun {key a b c d : Nat} =>
    denotes_st policy collection valuation (key := key) (a := a) (b := b) (c := c) (d := d)
  have rest : Denotes policy collection valuation tailSelect.input (ints [20, 30, 40, 50]) :=
    denotes_tailTerm_cons policy collection valuation st st st
  have bound : Denotes policy collection valuation
      (plusTerm (headTerm (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])) (.numeral 15))
      (int 25) := fun w => by
    rw [plusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply,
      denotes_headTerm_cons policy collection valuation (denotes_s policy collection valuation) w]
    exact Value.add_integer _ _ _
  have test (x : Value.{u}) : tailSelect.evalTest policy collection valuation x =
      .boolean (below policy 25 x) := by
    have hb := bound (fun slot => if slot = 7 then x else .set .empty)
    have hw := eval_witness policy collection valuation 7 x
    change eval policy collection valuation
      (ltTerm (plusTerm (headTerm (.tuple rfl [.numeral 10, .numeral 20, .numeral 30])) (.numeral 15))
        (.witness 7)) (fun slot => if slot = 7 then x else .set .empty) = _
    rw [ltTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.lt_apply, hb, hw]
    exact lt_eq_below policy 25 x
  rw [tailSelect.eval_of_denotes policy collection valuation (below policy 25) rest (fun x _ => test x)]
  simp [ints, below_integer]

/-- `Q!SubSeq` and `Q!\o` in the operand lower through checked INSTANCE replay to
the same operand, element slot and predicate as the unqualified call. -/
private theorem qualified_select_eq :
    qualifiedSelect.input = sliceSelect.input ∧ qualifiedSelect.elementSlot = sliceSelect.elementSlot ∧
      qualifiedSelect.test = sliceSelect.test := ⟨rfl, rfl, rfl⟩

/-! ### Fallbacks outside the interpretation -/

/-- `SelectSeq(SubSeq(<< >>, 2, Len(<< >>)), LAMBDA e : e # Head(<< >>)) = << >>`.
The predicate's `Head(<< >>)` is outside `Head`'s domain, but the empty operand
never applies it. -/
private theorem parsed_empty_window :
    emptyWindow.eval policy collection valuation = some (.tuple []) := by
  have nil : Denotes policy collection valuation (.tuple rfl [] : Expr) (.tuple []) := fun _ => rfl
  have len : Denotes policy collection valuation (lenTerm 0 (.tuple rfl [])) (int 0) := fun w =>
    (eval_lenTerm policy collection valuation 0 nil w).trans (Value.lenChoice_tuple _ _ _)
  have empty : Denotes policy collection valuation
      (subSeqTerm 1 (.tuple rfl []) (.numeral 2) (lenTerm 0 (.tuple rfl [])) (.numeral 2)) (.tuple []) :=
    denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation nil (num policy collection valuation 2) len
        (num policy collection valuation 2))
      (Value.subSeq_of_lt _ _ (m := 2) (n := 0) (by omega))
  rw [emptyWindow.eval_of_denotes policy collection valuation (fun _ => false) empty
    (nil_test (emptyWindow.evalTest policy collection valuation)), List.filter_nil]

/-- `SelectSeq(Head(S), LAMBDA e : TRUE)`: the operand `10` is not a sequence,
so the call is outside the interpretation. Pinned TLC rejects it. -/
private theorem parsed_not_sequence :
    notSequence.eval policy collection valuation = none := by
  apply notSequence.eval_of_nonsequence policy collection valuation
    (denotes_headTerm_cons policy collection valuation (denotes_s policy collection valuation))
  rw [Value.asSequence_eq_none]
  rintro ⟨graph, eq, _⟩
  have h := Value.asFunction_function graph
  rw [eq, Value.asFunction_integer] at h
  cases h

/-- `SelectSeq(S, LAMBDA e : e + 1)`: the predicate is the integer `11` at `10`,
so the call is outside the interpretation. Pinned TLC rejects it. -/
private theorem parsed_non_boolean :
    nonBoolean.eval policy collection valuation = none := by
  apply nonBoolean.eval_of_nonboolean policy collection valuation (denotes_s policy collection valuation)
    (x := int 10) (by simp)
  intro b h
  change eval policy collection valuation (plusTerm (.witness 0) (.numeral 1)) _ = _ at h
  rw [plusTerm, eval_numeric] at h
  simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply] at h
  exact Value.integer_ne_boolean _ b ((Value.add_integer _ 10 1).symm.trans h)

/-! ### State compositions from caller variables -/

private def xId : BindingId := .declared ⟨"fixture/SelectSeqSource", [.unit 11, .member 0]⟩
private def yId : BindingId := .declared ⟨"fixture/SelectSeqSource", [.unit 11, .member 1]⟩

open Classical in
/-- `SelectSeq(Append(x, y), LAMBDA e : e # y)` keeps the entries of `x` other
than `y`, in every state whose `x` is a sequence and for every `y`. -/
private theorem parsed_dropped (xs : List Value.{u}) (v : Value.{u})
    (hx : valuation.flexible xId = .tuple xs) (hy : valuation.flexible yId = v) :
    dropped.eval policy collection valuation = some (.tuple (xs.filter (fun e => decide (e ≠ v)))) := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple xs) := fun _ => hx
  have y : Denotes policy collection valuation (.flexible yId) v := fun _ => hy
  have appended : Denotes policy collection valuation dropped.input (.tuple (xs ++ [v])) :=
    denotes_appendTerm_tuple policy collection valuation x x x x y y
  rw [dropped.eval_of_denotes policy collection valuation _ appended
    (fun e _ => eval_ne_witness policy collection valuation 5 y e)]
  simp

open Classical in
/-- `SelectSeq(SubSeq(x, 2, Len(x)), LAMBDA e : e # Head(x))` keeps the entries
after the first that differ from it, in every state whose `x` is a nonempty
sequence. -/
private theorem parsed_window (first : Value.{u}) (rest : List Value.{u})
    (hx : valuation.flexible xId = .tuple (first :: rest)) :
    window.eval policy collection valuation =
      some (.tuple (rest.filter (fun e => decide (e ≠ first)))) := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple (first :: rest)) := fun _ => hx
  have len := fun {slot : Nat} => (fun w =>
    (eval_lenTerm policy collection valuation slot x w).trans (Value.lenChoice_tuple _ _ _) :
      Denotes policy collection valuation (lenTerm slot (.flexible xId))
        (.integer (first :: rest).length))
  have suffix : Denotes policy collection valuation window.input (.tuple rest) :=
    denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation x (num policy collection valuation 2) len
        (num policy collection valuation 2))
      ((Value.tailBody_eq_subSeq _ _ _).symm.trans (Value.tailBody_cons _ first rest))
  exact window.eval_of_denotes policy collection valuation _ suffix
    (fun e _ => eval_ne_witness policy collection valuation 2
      (denotes_headTerm_cons policy collection valuation x) e)

/-- The same `Window` call in a state whose `x` is `<< >>`: the operand is
`SubSeq(<< >>, 2, 0) = << >>`, so the predicate's `Head(<< >>)` is never applied. -/
private theorem parsed_window_empty (hx : valuation.flexible xId = .tuple []) :
    window.eval policy collection valuation = some (.tuple []) := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple []) := fun _ => hx
  have len : Denotes policy collection valuation (lenTerm 0 (.flexible xId)) (int 0) := fun w =>
    (eval_lenTerm policy collection valuation 0 x w).trans (Value.lenChoice_tuple _ _ _)
  have empty : Denotes policy collection valuation
      (subSeqTerm 1 (.flexible xId) (.numeral 2) (lenTerm 0 (.flexible xId)) (.numeral 2)) (.tuple []) :=
    denotes_of_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation x (num policy collection valuation 2) len
        (num policy collection valuation 2))
      (Value.subSeq_of_lt _ _ (m := 2) (n := 0) (by omega))
  rw [window.eval_of_denotes policy collection valuation (fun _ => false) empty
    (nil_test (window.evalTest policy collection valuation)), List.filter_nil]

/-! ### The old stub reading

`SelectSeq(<<10, 25, 30>>, LAMBDA e : e > 25)` is `<<30>>` in the mixed call,
as in pinned TLC. The tool-stub expansion `e = 25` would give `<<25>>`. -/

private theorem stub_direct_mixed :
    directSelect.eval policy collection valuation = some (ints [30]) := by
  rw [directSelect.eval_of_denotes policy collection valuation (below policy 25)
    (denotes_ints policy collection valuation [10, 25, 30])
    (fun x _ => eval_gt_witness policy collection valuation 0 25 x)]
  simp [ints, below_integer]

private theorem stub_direct_not_stub_reading :
    directSelect.eval policy collection valuation ≠ some (ints [25]) := by
  rw [stub_direct_mixed]
  intro h
  have := Graph.tuple_injective (Value.function_injective (Option.some.inj h))
  simp [Value.integer_injective.eq_iff] at this

open Lean in
run_cmd do
  let declarations := [``Sequences.SelectSeq.checkMixed, ``Sequences.SelectSeq.MixedCall.eval_eq_reference, ``Sequences.SelectSeq.MixedCall.eval_of_denotes,
    ``Sequences.SelectSeq.MixedCall.eval_of_nonsequence, ``Sequences.SelectSeq.MixedCall.eval_of_nonboolean, ``Sequences.SelectSeq.CheckedCall.eval_eq_reference,
    ``parsed_slice_select, ``parsed_append_select, ``parsed_tail_select, ``qualified_select_eq,
    ``parsed_empty_window, ``parsed_not_sequence, ``parsed_non_boolean, ``parsed_dropped,
    ``parsed_window, ``parsed_window_empty, ``Sequences.SelectSeq.check, ``stub_direct_mixed,
    ``stub_direct_not_stub_reading]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Mixed SelectSeq compositions, fallbacks and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.SequenceSelectSeqSource
