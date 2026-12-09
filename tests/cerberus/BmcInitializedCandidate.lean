module

import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
import Silmaril.Cerberus.Bmc.InitializedPointers.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Thms
import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Thms
import Silmaril.Cerberus.Bmc.InitializedModelReadout.Thms
import Silmaril.Cerberus.Bmc.InitializedFile.Thms
import Silmaril.Cerberus.Bmc.InitializedFile.Entry.Thms
import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs
import Silmaril.Cerberus.Bmc.InitializedThreads.Thms
import Silmaril.Cerberus.Bmc.InitializedReport.Thms
import Silmaril.Cerberus.Bmc.InitializedBlocking.Race.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Cerberus.Codec.Mem.Defs
meta import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs
meta import Silmaril.Cerberus.Bmc.InitializedPointers.Defs
meta import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
meta import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
meta import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Defs
meta import Silmaril.Cerberus.Bmc.InitializedModelReadout.Defs
meta import Silmaril.Cerberus.Bmc.InitializedFile.Defs
meta import Silmaril.Cerberus.Bmc.InitializedFile.Entry.Defs
meta import Silmaril.Cerberus.Bmc.CoreStoreValue.Defs
meta import Silmaril.Cerberus.Bmc.InitializedThreads.Defs
meta import Silmaril.Cerberus.Bmc.InitializedReport.Defs
meta import Silmaril.Cerberus.Bmc.InitializedBlocking.Script.Defs
meta import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcInitializedCandidate

open Silmaril.Cerberus Core Silmaril.Logic.Smt
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedCandidate

private abbrev EE := E Codec.wireModel Unit
private abbrev PE := Pexpr Codec.wireModel BaseType Sym
private def arg : Sym := ⟨⟨[]⟩, 1, .id "arg"⟩
private def argRef : Sym := ⟨⟨[]⟩, 1, .id "load address"⟩
private def dst : Sym := ⟨⟨[]⟩, 2, .id "destination"⟩
private def binder : Sym := ⟨⟨[]⟩, 3, .id "read"⟩
private def ty : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def param : ScalarParamInit.Parameter := ⟨arg, .object .pointer, ty⟩
private def input : ScalarParamInit.ScalarInputs param := ⟨17, ⟨100⟩, 4, 4, -7, by decide, by decide⟩
private def tyExpr : PE := .mk [] .ctype (.val (.ctype ty))
private def ptr (s : Sym) : PE := .mk [] (.object .pointer) (.sym s)
private def loadedPattern (b : Sym) : Core.Pattern Sym := .mk [] (.base (some b, .loaded .integer))
private def loadAct : PolarizedAction Codec.wireModel Unit BaseType Sym :=
  .mk .neg (.mk .unknown () (.load tyExpr (ptr argRef) .relaxed))
private def storeAct (b : Sym) : PolarizedAction Codec.wireModel Unit BaseType Sym :=
  .mk .pos (.mk .unknown () (.store false tyExpr (ptr dst) (.mk [] (.loaded .integer) (.sym b)) .relaxed))
private def treeFor (b : Sym) : EE :=
  .mk [] (.wseq (loadedPattern b) (.mk [] (.action loadAct)) (.mk [] (.action (storeAct b))))
private def tree : EE := treeFor binder

private def keys : CoreDirectData.InputKeys := fun k => k == arg.key || k == dst.key
private abbrev P (e : EE) := Profile Unit param input keys e

private def boolKey : Sym := ⟨⟨[]⟩, 4, .id "condition"⟩
private def boolRef : Sym := ⟨⟨[]⟩, 4, .id "condition use"⟩
private def booleanPattern (b : Sym) : Pattern Sym := .mk [] (.base (some b, .boolean))
private def boolLet (b : Sym) (rhs : PE) (body : EE) : EE := .mk [] (.let_ (booleanPattern b) rhs body)
private def boolSym (s : Sym) : PE := .mk [] .boolean (.sym s)
private def trueExpr : PE := .mk [] .boolean (.val .true)
private def falseExpr : PE := .mk [] .boolean (.val .false)
private def unitExpr : EE := .mk [] (.pure (.mk [] .unit (.val .unit)))
private def branch (cond : PE) (yes no : EE) : EE := .mk [] (.if_ cond yes no)
private def guarded (rhs : PE) : EE := boolLet boolKey rhs (branch (boolSym boolRef) tree unitExpr)
private def guardedTree : EE := guarded (.mk [] .boolean (.not falseExpr))

private def target : InitializedPointers.TargetInt := ⟨4, by decide, -128, 127, by decide⟩
private def destination : InitializedPointers.EvaluatedBinding := .objectPointer ⟨18, ⟨108⟩⟩
private def snapshot (provenance : Int) (binding : Option InitializedPointers.EvaluatedBinding) :
    InitializedPointers.Snapshot :=
  fun k => if k == arg.key then some (.objectPointer ⟨provenance, ⟨100⟩⟩) else if k == dst.key then binding else none

private def runtimeEnv (argProvenance : Int) (destination : Core.Dynamics.Val) : Core.Dynamics.Env :=
  Map.ofList [(arg, .object (.pointer (.allocated argProvenance 100))), (dst, destination), (binder, .false)]

private def file : Core.Dynamics.Program := ⟨none, .normal, ∅, ∅, ∅, [], ∅, ∅, ∅, ∅, ∅⟩

-- Evaluate the small SMT blocks independently, including mismatch cases.
private def check {e : EE} (p : P e) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    Bool × Bool × Bool × Bool :=
  let x := p.fixed () obs loc
  let sites := p.sites obs
  let terms := ScalarRfScript.inputs x.active
  let ρ := ScalarRfScript.encode w values
  let eval := fun t : Term =>
    t.eval (ScalarRfScript.declarations (ids p.metadata.preexec).length) ρ == some (.bool true)
  (((ScalarRfSmt.gateFixed sites x).witness w).check x.active x.initial,
    (ScalarRfSmt.rfAssertions sites x terms).all eval,
    (CoreCopySmt.assertions p.table terms).all eval,
    eval p.initPayloadTerm)

private def semanticCheck {parameter : ScalarParamInit.Parameter} {scalar : ScalarParamInit.ScalarInputs parameter}
    {e : EE} (p : Profile Unit parameter scalar keys e) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) : Bool :=
  let x := ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed () obs loc) values
  (x.witness w).check x.active x.initial && values.checkCopies x.active p.table.pairs &&
    values.storePayload p.init == some scalar.specifiedInteger &&
    (match Cat.Cached.evalChecks (x.env w) Cat.RC11.program with
     | .ok checks => checks.all id
     | .error _ => false)

private theorem semanticCheck_iff {parameter : ScalarParamInit.Parameter} {scalar : ScalarParamInit.ScalarInputs parameter}
    {e : EE} (p : Profile Unit parameter scalar keys e) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    semanticCheck p obs loc w values = true ↔ p.Bounded () obs loc w values := by
  let x := ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed () obs loc) values
  unfold semanticCheck Profile.Bounded WitnessSmt.Passes
  simp only [Cat.Cached.evalChecks_eq, Bool.and_eq_true, ScalarValues.checkCopies_iff, beq_iff_eq]
  have ha : (ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed () obs loc) values).active = (p.fixed () obs loc).active := rfl
  simp only [ha]
  cases Cat.RC11.program.evalChecks (x.env w) <;> simp [and_assoc, and_left_comm, and_comm]

private def checkBounded {parameter : ScalarParamInit.Parameter} {scalar : ScalarParamInit.ScalarInputs parameter}
    {e : EE} (p : Profile Unit parameter scalar keys e) (obs : Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) : Bool :=
  @decide (p.Bounded () obs loc w values) (decidable_of_iff _ (semanticCheck_iff p obs loc w values))

private theorem encodedRange {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) :
    @WitnessSmt.InRange n (ScalarRfScript.encode w values) := by
  intro i
  have he := (ScalarRfScript.encode_represents w values).rf i
  simp [WitnessSmt.readInt, he, (w.rf i).isLt]

-- The actual Core operands select runtime bindings. The destination's
-- numeric span is disjoint, so it cannot supply the load.
private def regression (e : EE) (readId storeId : ActionId) : Bool := Id.run do
  let some p := compile Unit param input keys e | return false
  let [(r, s)] := p.body.table.pairs | return false
  let read := p.lift r
  let store := p.lift s
  let env := runtimeEnv 17 (.object (.pointer (.allocated 18 108)))
  let some projected := InitializedPointerEnv.project p env target | return false
  let some localEnv := DirectScalarCandidate.bindResult (loadedPattern binder) (-7) env | return false
  let localFrame : Bool :=
    match Core.Dynamics.evalUpdate ∅ 1 file (InitializedPointerEnv.symbolOperand argRef) env,
      Core.Dynamics.evalUpdate ∅ 1 file (InitializedPointerEnv.symbolOperand dst) localEnv,
      localEnv.lookup binder with
    | .ok (.object (.pointer (.allocated p₀ a₀))), .ok (.object (.pointer (.allocated p₁ a₁))),
      some (.loaded (.specified (.integer z))) => p₀ == 17 && a₀ == 100 && p₁ == 18 && a₁ == 108 && z == -7
    | _, _, _ => false
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let obs := InitializedThreads.observations projected flags
  let some loc := p.location obs | return false
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨fun _ => p.init, fun i => i.val⟩
  let values := fun (init r s : Int) =>
    (⟨fun i => if i == read then some r else none,
      fun i => if i == p.init then some init else if i == store then some s else none⟩ :
        ScalarValues (ids p.metadata.preexec).length)
  let fixed := p.fixed () obs loc
  let good := values (-7) (-7) (-7)
  let ρ := ScalarRfScript.encode w good
  have hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ := encodedRange w good
  let some typed := InitializedReport.decodeRows projected flags () ρ hr false | return false
  let checkMissing := fun values =>
    (InitializedReport.decodeRows projected flags () (ScalarRfScript.encode w values) (encodedRange w values) false).isNone
  let decoded := ScalarRfScript.decodeValues _ ρ
  let recovered := WitnessSmt.decode ρ hr
  let c := (p.decodedMetadata () obs loc decoded).candidate recovered
  let pre := p.metadata.preexec
  let footprint := GenericExtraction.footprint pre () c false
  let reported := GenericExtraction.projectedActions pre () c false
  return localFrame && ids p.metadata.preexec == [0, readId, storeId] && p.metadata.preexec.data.isEmpty &&
    (obs.span r).base.index == 100 && (obs.span r).max.index == 103 &&
    (obs.span s).base.index == 108 && (obs.span s).max.index == 111 &&
    decide (p.sites obs read = p.sites obs p.init) &&
    fixed.initial p.init && fixed.active p.init && loc read p.init && !loc read store &&
    recovered.rf read == p.init && checkBounded p obs loc recovered decoded &&
    footprint.guardTrue == [0, readId, storeId] && footprint.rfTrue == [(0, readId)] &&
    reported.map GenericExtraction.ActionView.id == [readId, storeId] &&
    decide (typed.map InitializedReport.Row.erase = reported) &&
    decide (typed.map InitializedReport.Row.detail =
      [.signedIntLoad ⟨17, ⟨100⟩⟩ (-7), .signedIntStore ⟨18, ⟨108⟩⟩ (-7)]) &&
    checkMissing { good with readResult := fun _ => none } &&
    checkMissing { good with storePayload := fun i => if i == p.init then some (-7) else none } &&
    checkMissing (values (-7) (-7) 128) &&
    (GenericExtraction.reportRelation pre () c false .rf).isEmpty &&
    check p obs loc w (values (-7) (-7) (-7)) == (true, true, true, true) &&
    check p obs loc w (values (-8) (-8) (-8)) == (true, true, true, false) && -- initializer mismatch
    check p obs loc w (values (-7) (-7) (-8)) == (true, true, false, true) && -- copy mismatch
    check p obs loc { w with rf := fun _ => store } (values (-7) (-7) (-7)) == (false, false, true, true)

#guard regression tree 2 5
#guard regression guardedTree (pathId [0, 0, 0]) (pathId [0, 0, 1])

private def inactiveLetRegression : Bool := Id.run do
  let some p := compile Unit param input keys (guarded falseExpr) | return false
  let [(r, s)] := p.body.table.pairs | return false
  let some projection := InitializedPointerEnv.project p (runtimeEnv 17 (.object (.pointer (.allocated 18 108)))) target
    | return false
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let obs := InitializedThreads.observations projection flags
  let some loc := p.location obs | return false
  let x := p.fixed () obs loc
  return x.active p.init && !x.active (p.lift r) && !x.active (p.lift s) &&
    (InitializedPointerEnv.project p (Map.ofList [(arg, .object (.pointer (.allocated 17 100)))]) target).isNone

#guard inactiveLetRegression

-- Static writes clear the fresh Boolean key, even from a seeded table.
#guard
  let seed : CoreDirectData.Taints := fun k => if keys k then [] else [91]
  match walkDirect seed [] guardedTree with
  | some (last, data) =>
    data == [(pathId [0, 0, 0], pathId [0, 0, 1])] &&
      (last boolKey.key).isEmpty && last binder.key == [pathId [0, 0, 0]]
  | none => false

-- Actual runtime base-pattern matching preserves the destination pointer
-- through the Boolean child and then the local integer binder.
#guard
  let env := runtimeEnv 17 (.object (.pointer (.allocated 18 108)))
  match Core.Dynamics.matchPattern (booleanPattern boolKey) .true with
  | none => false
  | some binds =>
    let body := Core.Dynamics.extendEnv binds env
    match DirectScalarCandidate.bindResult (loadedPattern binder) (-7) body with
    | none => false
    | some storeEnv =>
      match body.lookup boolRef, Core.Dynamics.evalUpdate ∅ 1 file (InitializedPointerEnv.symbolOperand dst) storeEnv with
      | some .true, .ok (.object (.pointer (.allocated prov addr))) => prov == 18 && addr == 108
      | _, _ => false

-- Alias the destination numerically to admit a second bounded RF choice.
-- The weak negative load has no po/data edge to the motif store. The test
-- checks both bounded choices with pinned CAT, not operational execution.
private def blockingRegression : Bool := Id.run do
  let some p := compile Unit param input keys tree | return false
  let [(r, s)] := p.body.table.pairs | return false
  let some c := InitializedPointers.project p (snapshot 17 (some (.objectPointer ⟨17, ⟨100⟩⟩))) target | return false
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let obs := InitializedThreads.observations c flags
  let some loc := p.location obs | return false
  let initChoice : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨fun _ => p.init, fun i => i.val⟩
  let other := { initChoice with rf := fun _ => p.lift s }
  let shifted := { other with clock := fun i => 2 * other.clock i }
  let values := fun val => (⟨fun i => if i == p.lift r then some val else none,
    fun i => if i == p.init then some (-7) else if i == p.lift s then some val else none⟩ :
      ScalarValues (ids p.metadata.preexec).length)
  let model := ScalarRfScript.encode initChoice (values (-7))
  let some term := InitializedBlocking.decodeClause c flags () model (encodedRange initChoice (values (-7))) false
    | return false
  let next := ScalarRfScript.encode other (values (-7))
  let x := p.fixed () obs loc
  let m := p.decodedMetadata () obs loc (ScalarRfScript.decodeValues _ next)
  let cNext := m.candidate (WitnessSmt.decode next (encodedRange other (values (-7))))
  let .ok (.execution view) := GenericExtraction.Cached.extract p.metadata.preexec () cNext false | return false
  let fp := GenericExtraction.footprint p.metadata.preexec () (InitializedBlocking.candidate x initChoice) false
  let Γ := ScalarRfScript.declarations (ids p.metadata.preexec).length
  return fp.rfTrue == [(0, 2)] && fp.coTrue == [(0, 5)] &&
    view.ub == [("race", [])] && view.raceFree &&
    checkBounded p obs loc initChoice (values (-7)) && checkBounded p obs loc other (values (-7)) &&
    checkBounded p obs loc shifted (values (-8)) &&
    InitializedBlocking.blockerSort Γ term == some .bool &&
    (InitializedBlocking.blockerSort [] term).isNone &&
    term.eval Γ model == some (.bool false) &&
    term.eval Γ next == some (.bool true) &&
    -- Not a valid witness: tie the clocks to isolate loss of the old co pair.
    term.eval Γ (ScalarRfScript.encode { initChoice with clock := fun _ => 0 } (values (-7))) == some (.bool true) &&
    (InitializedBlocking.clause c flags () loc other false).eval Γ
      (ScalarRfScript.encode shifted (values (-8))) == some (.bool false)

#guard blockingRegression

private def emptyBlockingRegression : Bool := Id.run do
  let body : EE := .mk [] (.pure (.mk [] .unit (.val .unit)))
  let some p := compile Unit param input keys body | return false
  let some c := InitializedPointers.project p (snapshot 17 none) target | return false
  let flag : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let some loc := p.location (InitializedThreads.observations c flag) | return false
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨id, fun _ => 0⟩
  let Γ := ScalarRfScript.declarations (ids p.metadata.preexec).length
  let empty : ScalarValues (ids p.metadata.preexec).length := ⟨fun _ => none, fun i => if i == p.init then some (-7) else none⟩
  let ρ := ScalarRfScript.encode w empty
  let some s := InitializedThreads.script c () flag | return false
  let some s' := InitializedBlocking.append c flag () ρ (encodedRange w empty) false | return false
  let term := InitializedBlocking.clause c flag () loc w false
  return term.eval Γ (fun _ => .bool false) == some (.bool false) &&
    s'.decls == s.decls && s'.asserts == s.asserts ++ [term] &&
    s'.cmds == s.cmds.dropLast ++ [.assert term, .checkSat] && s'.wellFormed &&
    decide (s.Holds ρ) && !decide (s'.Holds ρ)

#guard emptyBlockingRegression

#guard match compile Unit param input keys tree with
  | none => false
  | some p =>
    -- Address 100 still matches, but the full parameter constructor does not.
    (InitializedPointers.project p (snapshot 23 (some destination)) target).isNone &&
    (InitializedPointers.project p (snapshot 17 none) target).isNone &&
    (InitializedPointers.project p (snapshot 17 (some .other)) target).isNone &&
    (InitializedPointers.project p (snapshot 17 (some destination)) { target with bytes := 8, positive := by decide }).isNone

#guard match compile Unit param input keys tree with
  | none => false
  | some p =>
    (InitializedPointerEnv.project p (runtimeEnv 23 (.object (.pointer (.allocated 18 108)))) target).isNone &&
    (InitializedPointerEnv.project p (runtimeEnv 17 (.object (.pointer (.unprovenanced 108)))) target).isNone &&
    (InitializedPointerEnv.project p (runtimeEnv 17 .false) target).isNone &&
    (InitializedPointerEnv.project p (Core.Dynamics.extendEnv [(argRef, .true)]
      (runtimeEnv 17 (.object (.pointer (.allocated 18 108))))) target).isNone

-- The motif binder would overwrite the destination pointer's key, despite a different display name.
#guard (compile Unit param input keys (treeFor ⟨⟨[]⟩, 2, .id "clobber"⟩)).isNone

-- The same-key integer motif would taint an active Boolean scope; the
-- same-key parameter alias would destroy the pointer frame.
#guard (compile Unit param input keys (boolLet binder trueExpr tree)).isNone &&
  (compile Unit param input keys (boolLet argRef trueExpr tree)).isNone

-- Unsupported syntax in a pure-if arm or effectful branch fails closed.
private def unsupportedRhs : PE := .mk [] .boolean (.let_ (booleanPattern binder) trueExpr trueExpr)
#guard (compile Unit param input keys (boolLet boolKey (.mk [] .boolean (.if_ trueExpr trueExpr unsupportedRhs)) tree)).isNone &&
  (compile Unit param input keys (branch trueExpr unitExpr (boolLet boolKey unsupportedRhs tree))).isNone

-- A same-key reference to an earlier load binder is not a lexical Boolean
-- binding. Nor does a Boolean binding leak to a sequence continuation.
private def discard (x y : EE) : EE := .mk [] (.wseq (.mk [] (.base (none, .unit))) x y)
#guard (compile Unit param input keys (discard tree (boolLet boolKey (boolSym binder) unitExpr))).isNone &&
  (compile Unit param input keys (discard guardedTree (branch (boolSym boolRef) tree unitExpr))).isNone

-- The inner let reads the outer value before shadowing its key. Its false
-- branch is taken, but the sibling fork arm and discard continuation still
-- see the outer true value. The inactive RHS would need greater eval fuel.
private def readoutFence : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def slowRhs : PE := .mk [] .boolean (.not (.mk [] .boolean (.not trueExpr)))
private def readoutTree : EE := boolLet boolKey trueExpr (discard
  (.mk [] (.par [
    boolLet boolRef (.mk [] .boolean (.not (boolSym boolKey)))
      (branch (boolSym boolKey) (boolLet boolKey slowRhs readoutFence) (.mk [] (.bound tree))),
    branch (boolSym boolRef) readoutFence unitExpr,
    unitExpr]))
  (branch (boolSym boolRef) readoutFence unitExpr))

private def readoutIds : List ActionId :=
  [[0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 1], [0, 0, 1, 0], [0, 1, 0]].map pathId

#guard match compile Unit param input keys readoutTree with
  | none => false
  | some p => InitializedGuardReadout.ordinaryIds p () == readoutIds

private def readoutEnv : Core.Dynamics.Env :=
  Core.Dynamics.extendEnv [(boolRef, .false)] (runtimeEnv 17 (.object (.pointer (.allocated 18 108))))

example : ∃ rhs', ConcreteSelection.Erases slowRhs rhs' ∧
    Core.Dynamics.evalUpdate ∅ 2 file rhs' readoutEnv = .error (.unsupported "SeqRMW pure evaluation depth") :=
  ⟨_, .not (.not (.true_ [])), rfl⟩

-- Construct a concrete witness with only two units of fuel per selected
-- pure operand. No proof of evaluation is supplied for the inactive RHS.
open InitializedGuardReadout in
example : Collects file 2 (fun _ => some (-7)) readoutEnv [] readoutTree readoutIds := by
  refine .let_ (b := true) (bs := [(boolKey, .true)]) ⟨_, .true_ [], rfl⟩ rfl ?_
  refine .weak (pat := .mk [] (.base (none, .unit))) (xs := readoutIds.take 3) (ys := readoutIds.drop 3) rfl ?_ ?_
  · refine .par (.cons (l := readoutIds.take 2) ?_
      (.cons (l := [pathId [0, 0, 1, 0]]) ?_ (.cons .pure .nil)))
    · refine .let_ (b := false) (bs := [(boolRef, .false)]) ⟨_, .not (.sym [] boolKey), rfl⟩ rfl ?_
      exact .branch (b := false) ⟨_, .sym [] boolKey, rfl⟩
        (.bound (.weak (pat := loadedPattern binder) rfl .action .action))
    · exact .branch (b := true) ⟨_, .sym [] boolRef, rfl⟩ .action
  · exact .branch (b := true) ⟨_, .sym [] boolRef, rfl⟩ .action

-- Only the false arm's motif gets cells. Both motifs remain in the exact
-- copy table, but the partial readout does not bind the inactive one.
private def modelTree : EE := boolLet boolKey trueExpr
  (boolLet boolRef (.mk [] .boolean (.not (boolSym boolKey))) (branch (boolSym boolKey) tree tree))
private def inactiveMotif : CoreAdapter.Path := [0, 0, 0]
private def selectedMotif : CoreAdapter.Path := [0, 0, 1]

private def motifEnv (env : Core.Dynamics.Env) : Core.Dynamics.Env :=
  Core.Dynamics.extendEnv [(boolRef, .false)] (Core.Dynamics.extendEnv [(boolKey, .true)] env)

private def modelVisits (env body : Core.Dynamics.Env) : List (InitializedGuardReadout.Visit Unit) :=
  [((CoreAdapter.child selectedMotif 0, loadAct), env), ((CoreAdapter.child selectedMotif 1, storeAct binder), body)]

-- This exact trace is forced by the lexical derivation using the supplied
-- model cells. The inactive motif has no lookup or environment in the trace.
open InitializedGuardReadout in
private theorem model_trace (env body : Core.Dynamics.Env) (cells : ReadCells)
    (hb : sequenceEnv cells selectedMotif (motifEnv env) (loadedPattern binder) = some body) :
    Trace file 2 cells env [] modelTree (modelVisits (motifEnv env) body) := by
  refine .let_ (b := true) (bs := [(boolKey, .true)]) ⟨_, .true_ [], rfl⟩ rfl ?_
  refine .let_ (b := false) (bs := [(boolRef, .false)]) ⟨_, .not (.sym [] boolKey), ?_⟩ rfl ?_
  · have hs : Core.Dynamics.evalUpdate ∅ 1 file (.mk [] () (.sym boolKey))
        (Core.Dynamics.extendEnv [(boolKey, .true)] env) = .ok .true := by
      rw [Core.Dynamics.evalUpdate]
      rw [show (Core.Dynamics.extendEnv [(boolKey, .true)] env).lookup boolKey = some .true from Map.lookup_insert _ _ _]
      rfl
    rw [Core.Dynamics.evalUpdate]
    dsimp only
    rw [List.mapM_cons, hs]
    rfl
  refine .branch (b := false) ⟨_, .sym [] boolKey, ?_⟩ ?_
  · rw [Core.Dynamics.evalUpdate,
      show (Core.Dynamics.extendEnv [(boolRef, .false)] (Core.Dynamics.extendEnv [(boolKey, .true)] env)).lookup boolKey =
        some .false from Map.lookup_insert _ _ _]
    rfl
  exact .weak (pat := loadedPattern binder) hb .action .action

-- Exercise the theorem composition with the satisfying model as an explicit
-- premise (not an expanded SMT test). This is the nested-let fixture whose
-- incoming binder already has a Boolean value.
open InitializedGuardReadout InitializedModelReadout in
example (p : P modelTree) (c : InitializedPointers.Projection p (InitializedPointerEnv.snapshot readoutEnv) target)
    (flags : InitializedThreads.Flags p) (s : Script) (hs : InitializedThreads.script c () flags = some s)
    (ρ : Model) (hm : s.Holds ρ)
    (hselected : pathId (CoreAdapter.child selectedMotif 1) ∈ ordinaryIds p ()) :
    ∃ loc, p.location (InitializedThreads.observations c flags) = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (fuel : Nat) (rows : List (Visit Unit)),
        let x := p.fixed () (InitializedThreads.observations c flags) loc
        let values := ScalarRfScript.decodeValues _ ρ
        Trace file fuel (cells p x.active values) readoutEnv [] modelTree rows ∧
          Nonempty (MotifOperands p x.active (WitnessSmt.decode ρ hr) values file rows selectedMotif
            (loadedPattern binder) (.mk [] (.action loadAct)) (.mk [] (.action (storeAct binder)))) := by
  obtain ⟨loc, hl, hr, _, _, _, hb, _, _, _, _, ⟨n, hn⟩, _, _⟩ :=
    extract_readout c flags () s hs ρ hm false file
  obtain ⟨rows, ht, hid⟩ := Trace.of_collects (hn n (Nat.le_refl _))
  refine ⟨loc, hl, hr, n, rows, ht, motif_operands p () _ loc _ _ hb ht hid ?_ hselected⟩
  simp only [modelTree, boolLet, branch, tree, treeFor]
  rw [DirectScalarCandidate.sequenceSites, DirectScalarCandidate.sequenceSites, DirectScalarCandidate.sequenceSites]
  apply List.mem_append_right
  rw [DirectScalarCandidate.sequenceSites]
  exact List.mem_cons_self

private abbrev TypedCoreFile := Core.File Codec.wireModel BaseType Unit
private abbrev TypedDecl := FunDecl Codec.wireModel BaseType Unit
private def procKey : Sym := ⟨⟨[]⟩, 11, .id "target procedure"⟩
private def infoKey : Sym := ⟨⟨[]⟩, 11, .id "funinfo description"⟩
private def queryKey : Sym := ⟨⟨[]⟩, 11, .id "query description"⟩
private def mainKey : Sym := ⟨⟨[]⟩, 12, .id "not selected"⟩
private def paramAnnots : List Annot := [.loc .unknown]
private def annotatedInt : Ctype := .mk paramAnnots (.basic (.integer (.signed .int)))
private def proc (params : List (Sym × BaseType)) (body : EE) : TypedDecl :=
  .procedure .unknown (some 23) .unit params body
private def coreParams : List (Sym × BaseType) := [(arg, .object .pointer)]
private def annotations : List (Option Sym × Ctype) := [(some argRef, annotatedInt)]
private def info (params : List (Option Sym × Ctype)) (variadic : Bool := false) :
    Loc × Attributes × Ctype × List (Option Sym × Ctype) × Bool × Bool :=
  (.unknown, .mk [], .mk [] .void, params, variadic, true)
private def coreFile (decl : TypedDecl) (params : List (Option Sym × Ctype)) : TypedCoreFile :=
  ⟨some mainKey, .normal, ∅, ∅, ∅, [], Map.ofList [(procKey, decl)], ∅,
    Map.ofList [(infoKey, info params)], ∅, ∅⟩
private def typedFile : TypedCoreFile := coreFile (proc coreParams modelTree) annotations
private def observe : InitializedFile.Observations := fun _ => ⟨17, ⟨100⟩, 4, 4, -7, by decide, by decide⟩

-- File lookup, including the actual annotation list and body, is by the
-- function and parameter keys, despite their distinct display descriptions.
example : InitializedFile.select typedFile queryKey = some ⟨arg, paramAnnots, modelTree⟩ := rfl

#guard
  let rejects := fun f : TypedCoreFile => (InitializedFile.select f queryKey).isNone
  let decl := proc coreParams modelTree
  (InitializedFile.select typedFile mainKey).isNone &&
    rejects { typedFile with funInfo := Map.ofList [(mainKey, info annotations)] } &&
    rejects (coreFile decl [(some dst, annotatedInt)]) && rejects (coreFile decl [(none, annotatedInt)]) &&
    rejects (coreFile decl [(some arg, .mk [] (.basic (.integer (.unsigned .int))))]) &&
    rejects (coreFile decl []) && rejects (coreFile decl (annotations ++ annotations)) &&
    rejects (coreFile (proc [] modelTree) annotations) &&
    rejects (coreFile (proc (coreParams ++ [(dst, .object .pointer)]) modelTree) annotations) &&
    rejects (coreFile (proc [(arg, .loaded .pointer)] modelTree) annotations) &&
    rejects (coreFile (.procedureDecl .unknown .unit [.object .pointer]) annotations) &&
    rejects { typedFile with funInfo := Map.ofList [(infoKey, info annotations true)] } &&
    rejects { typedFile with callingConvention := .innerArg } &&
    rejects { typedFile with globs := [(dst, .declaration (.object .pointer, ty))] }

#guard
  let bad := coreFile (proc coreParams (boolLet boolKey unsupportedRhs modelTree)) annotations
  (InitializedFile.select bad queryKey).isSome && (InitializedFile.compile Unit bad queryKey keys observe).isNone

-- An incoming alias of the parameter key contains a non-pointer. The
-- entry operation replaces it; the destination must come from the ambient map.
private def incoming : Core.Dynamics.Env := Map.ofList [(argRef, .true), (binder, .false), (boolRef, .true)]
private def entryAmbient : Core.Dynamics.Env :=
  Core.Dynamics.extendEnv [(dst, .object (.pointer (.allocated 18 108)))] incoming

#guard
  let prepare := fun env => InitializedFile.Entry.prepare Unit typedFile queryKey keys observe env target
  (prepare incoming).isNone &&
    (prepare (Core.Dynamics.extendEnv [(dst, .true)] incoming)).isNone &&
    (prepare (Core.Dynamics.extendEnv [(dst, .object (.pointer (.unprovenanced 108)))] incoming)).isNone

private def modelReadoutRegression : Bool := Id.run do
  let some entry := InitializedFile.Entry.prepare Unit typedFile queryKey keys observe entryAmbient target | return false
  let selected := entry.compiled
  let p := selected.profile
  let env := InitializedFile.Entry.environment selected entryAmbient
  let bindingsOk : Bool :=
    match entryAmbient.lookup argRef, env.lookup arg, env.lookup argRef, env.lookup dst, env.lookup boolRef with
    | some .true, some (.object (.pointer (.allocated p₀ a₀))), some (.object (.pointer (.allocated p₁ a₁))),
      some (.object (.pointer (.allocated pd ad))), some .true =>
      p₀ == 17 && a₀ == 100 && p₁ == 17 && a₁ == 100 && pd == 18 && ad == 108
    | _, _, _, _, _ => false
  let [(l₀, r₀), (l₁, r₁)] := p.table.pairs | return false
  let projected := entry.pointers
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let obs := InitializedThreads.observations projected flags
  let some loc := p.location obs | return false
  let fixed := p.fixed () obs loc
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨fun _ => p.init, fun i => i.val⟩
  let values : ScalarValues (ids p.metadata.preexec).length :=
    ⟨fun i => if i == l₁ then some (-7) else none,
      fun i => if i == p.init || i == r₁ then some (-7) else none⟩
  let model := ScalarRfScript.encode w values
  let hr := encodedRange w values
  let decoded := ScalarRfScript.decodeValues _ model
  let choices := WitnessSmt.decode model hr
  let cells := InitializedModelReadout.cells p fixed.active decoded
  let bodyEnv := motifEnv env
  let some storeEnv := InitializedGuardReadout.sequenceEnv cells selectedMotif bodyEnv (loadedPattern binder)
    | return false
  let visits := modelVisits bodyEnv storeEnv
  let [load, store] := visits | return false
  let evalPtr := fun row : InitializedGuardReadout.Visit Unit => do
    let .mk ann (.object .pointer) (.sym s) ← InitializedGuardReadout.pointerExpr row.1.2 | none
    (Core.Dynamics.evalUpdate ∅ 1 file (.mk ann () (.sym s)) row.2).toOption
  let [_, _, li, si] := Cat.vertices (ids p.body.metadata.preexec).length | return false
  let pointersOk := match evalPtr load, evalPtr store, projected.cells li, projected.cells si with
    | some (.object (.pointer (.allocated lp la))), some (.object (.pointer (.allocated sp sa))),
      .memory lf, .memory sf => ⟨lp, ⟨la⟩⟩ == lf && ⟨sp, ⟨sa⟩⟩ == sf &&
        lf == ⟨17, ⟨100⟩⟩ && sf == ⟨18, ⟨108⟩⟩
    | _, _, _, _ => false
  let some rows := InitializedReport.decodeRows projected flags () model hr false | return false
  let chosen := visits.map (fun row => pathId row.1.1)
  return bindingsOk && checkBounded p obs loc choices decoded && choices.rf l₁ == p.init &&
    InitializedModelReadout.pairAt p inactiveMotif == some (l₀, r₀) &&
    InitializedModelReadout.pairAt p selectedMotif == some (l₁, r₁) &&
    (decoded.readResult l₀).isNone && (decoded.storePayload r₀).isNone && (cells inactiveMotif).isNone &&
    (InitializedGuardReadout.sequenceEnv cells inactiveMotif bodyEnv (loadedPattern binder)).isNone &&
    cells selectedMotif == some (-7) && pointersOk && CoreStoreValue.evaluate file store.2 store.1.2 == some (-7) &&
    (InitializedModelReadout.cells p fixed.active { decoded with storePayload := fun _ => some 8 }
      selectedMotif).isNone &&
    InitializedGuardReadout.ordinaryIds p () == chosen && rows.map (fun row => row.erase.id) == chosen

#guard modelReadoutRegression

-- Check script emission and evaluation on the initializer-only typed file.
-- The multi-vertex regression above uses bounded semantics, not expanded SMT.
#guard Id.run do
  let unitFile := coreFile (proc coreParams unitExpr) annotations
  let some entry := InitializedFile.Entry.prepare Unit unitFile queryKey keys observe incoming target | return false
  let p := entry.compiled.profile
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let some script := entry.script () flags | return false
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨id, fun _ => 0⟩
  let values : ScalarValues (ids p.metadata.preexec).length := ⟨fun _ => none, fun _ => some (-7)⟩
  return script.wellFormed && decide (script.Holds (ScalarRfScript.encode w values))

private def inactive : EE :=
  .mk [] (.if_ (.mk [] .boolean (.val .true)) (.mk [] (.pure (.mk [] .unit (.val .unit)))) tree)

-- No guard-based hiding of missing operand observations during projection.
#guard match compile Unit param input keys inactive with
  | none => false
  | some p => (InitializedPointers.project p (snapshot 17 none) target).isNone &&
    (InitializedPointerEnv.project p (Map.ofList [(arg, .object (.pointer (.allocated 17 100)))]) target).isNone

-- The fence needs no value, and neither the inactive motif nor the hidden
-- initializer requires a cell for row enrichment (this is not SAT evidence).
private def fenceReportRegression : Bool := Id.run do
  let fence : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
  let body : EE := .mk [] (.par [inactive, fence])
  let some p := compile Unit param input keys body | return false
  let some projection := InitializedPointers.project p (snapshot 17 (some destination)) target | return false
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length := ⟨fun _ => p.init, fun i => i.val⟩
  let empty : ScalarValues (ids p.metadata.preexec).length := ⟨fun _ => none, fun _ => none⟩
  let some rows := InitializedReport.decodeRows projection flags () (ScalarRfScript.encode w empty)
    (encodedRange w empty) false | return false
  return decide (rows.map InitializedReport.Row.detail = [.fence]) &&
    decide (rows.map (fun row => row.erase.form) = [.fence .seqCst])

#guard fenceReportRegression

private def nested : EE :=
  let seq (x y : EE) : EE := .mk [] (.sseq (.mk [] (.base (none, .unit))) x y)
  let unit : EE := .mk [] (.pure (.mk [] .unit (.val .unit)))
  .mk [] (.par [seq (seq tree tree) (.mk [] (.par [tree, unit])), tree])

-- Same-thread sequential read, direct child read, and sibling-arm read all
-- select the first ordinary store. The first read selects the initializer.
private def forkRegression : Bool := Id.run do
  let some p := compile Unit param input keys nested | return false
  let [(r₀, s₀), (r₁, _), (r₂, _), (r₃, _)] := p.body.table.pairs | return false
  let env := snapshot 17 (some (.objectPointer ⟨17, ⟨100⟩⟩))
  let some projection := InitializedPointers.project p env target | return false
  let flags : InitializedThreads.Flags p := ⟨fun _ => false, fun _ _ => false⟩
  let obs := InitializedThreads.observations projection flags
  let some loc := p.location obs | return false
  let x := p.fixed () obs loc
  let w : WitnessSmt.Choices (ids p.metadata.preexec).length :=
    ⟨fun i => if i == p.lift r₀ then p.init else p.lift s₀, fun i => i.val⟩
  let η := x.env w
  let a := p.lift s₀
  let b := p.lift r₁
  let c := p.lift r₂
  let d := p.lift r₃
  let pair := fun i j => (actionId p.metadata.preexec i, actionId p.metadata.preexec j)
  return (Cat.vertices (ids p.body.metadata.preexec).length).map (InitializedThreads.ordinaryTag p) ==
      [2, 2, 2, 2, 3, 3, 5, 5] &&
    ((ScalarRfSmt.gateFixed (p.sites obs) x).witness w).check x.active x.initial &&
    p.metadata.preexec.po.contains (pair a b) && !p.metadata.preexec.asw.contains (pair a b) &&
    !p.metadata.preexec.po.contains (pair a c) && p.metadata.preexec.asw.contains (pair a c) &&
    !p.metadata.preexec.po.contains (pair a d) && !p.metadata.preexec.asw.contains (pair a d) &&
    η.baseRel .rfi a b && !η.baseRel .rfe a b &&
    !η.baseRel .rfi a c && η.baseRel .rfe a c &&
    !η.baseRel .rfi a d && η.baseRel .rfe a d &&
    !η.baseRel .rfi p.init (p.lift r₀) && η.baseRel .rfe p.init (p.lift r₀)

#guard forkRegression

end Silmaril.Tests.Cerberus.BmcInitializedCandidate
