module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Store.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Compiler.Core.Source.PureArena.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics Core.PureEval MemoryTrace IntSlot
open Silmaril.Compile.Core.Verified.ConvInt

theorem SelectedReturn.occurrenceProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} (r : SelectedReturn s) :
    CoreActionMetadata.occurrences [0,1] s.spine.ret = [(c.reader.resultPath, finalAction r.load)] := by
  have inner := parseLoad_eq r.parses
  have site := r.site
  rw [← inner] at site
  have path : [0,1,0,0,0,1] = c.reader.resultPath := by
    change some [([0,1,0,0,0,1],Preexec.Polarity.pos,ConcreteRC11.Form.load .na)] = _ at site
    exact congrArg (fun xs : Option (List SourceRow) => xs.map (List.map Prod.fst)) site |> Option.some.inj |> List.cons.inj |> And.left
  rw [← r.actual, ← inner, ← path]
  simp [CoreActionMetadata.occurrences, CoreAdapter.child, returnBody, BodyRead.Wrapper.Control.epilogue,
    BodyRead.Wrapper.Control.transfer, loadTaskExpr, finalAction]

private theorem savedLabels {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b) :
    (Map.ofList (saves e.body).reverse : Labels).lookup r.ctl.runLabel =
      some ([r.ctl.saved],r.ctl.savedBody ()) := by
  have yes : (arms true).arm.body (arms true).discardAnn = s.spine.yes := (arms true).actual
  have no : (arms false).arm.body (arms false).discardAnn = s.spine.no := (arms false).actual
  have all : saves e.body = [(r.ctl.saveLabel,[r.ctl.saved],r.ctl.savedBody ())] := by
    rw [← s.actual]
    simp [Prefix.body, Prefix.conditionSeq, Prefix.testSeq, Prefix.testBody, ← yes, ← no, ← r.actual, ← r.save,
      ArmSpine.body, ArmSpine.tail, Interleave.literal, returnBody, BodyRead.Wrapper.Control.epilogue,
      BodyRead.Wrapper.Control.transfer, BodyRead.Wrapper.Control.save, BodyRead.Wrapper.Control.savedBody,
      saves, TruthStage.body, r.truthNoSave]
  rw [all]
  change Finmap.lookup (MapKey.key r.ctl.runLabel)
    ((∅ : Labels).insert r.ctl.saveLabel ([r.ctl.saved],r.ctl.savedBody ())) = _
  rw [show MapKey.key r.ctl.runLabel = MapKey.key r.ctl.saveLabel from r.labelKey]
  exact Map.lookup_insert _ _ _

private theorem pEffect (b : EE) (env : Env) : Interleave.Plain (.effectExpr b env) :=
  ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
private theorem pPure (b : PE) (env : Env) : Interleave.Plain (.pureExpr b env) :=
  ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
private theorem pValue (v : Val) : Interleave.Plain (.value v) :=
  ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩

/-- From the real post-arm continuation, read the written slot and transfer to
its lexical saved return. No other memory operation occurs in this segment. -/
theorem SelectedReturn.linkReturnProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr old value : Int}
    (held : Mem.Concrete.InitializedInt.Holds m id addr value) (fits : IsInt value)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ final, LinkedStep file labels id addr .read value (s.afterArm base m id addr old)
      ⟨.value (specified value),[],final⟩ ∧
      Mem.Concrete.InitializedInt.Holds final id addr value := by
  let ctl := r.ctl
  let p := s.spine
  let env := extendEnv [(c.projection.global.name,.object (.pointer (.allocated id addr)))] base
  let boundary := Frame.procedureReturn (Map.ofList (saves e.body).reverse)
  let kp := [Frame.strongBind p.procedurePat p.save env, boundary]
  let ke := Frame.strongBind (BodyRead.Wrapper.discard ctl.ann.epilogueDiscard) (ctl.epilogue ()) env :: kp
  let kr := Frame.strongBind ctl.resultPattern (ctl.transfer () ()) env :: ke
  let k := Frame.bound :: kr
  let inner := loadTaskExpr r.load
  let box : EE := .mk ctl.ann.bound (.bound inner)
  let bind : EE := .mk ctl.ann.resultSeq (.sseq ctl.resultPattern box (ctl.transfer () ()))
  have start : MemoryTrace.Step file labels false (s.afterArm base m id addr old) none
      ⟨.effectExpr (returnBody ctl inner) env,kp,m⟩ := by
    apply MemoryTrace.Step.next _ (pEffect _ _)
    have ret : returnBody ctl inner = p.ret := (congrArg (returnBody ctl) (parseLoad_eq r.parses)).trans r.actual
    change requestAux file labels m (.value .unit) (.strongBind p.afterBranchPat p.ret env :: kp) false = _
    rw [← ret, show p.afterBranchPat = _ from r.afterPat]
    simp [BodyRead.Wrapper.discard, matchPattern, extendEnv, requestAux, awaitsScheduling]
  have epilogue : MemoryTrace.Step file labels false ⟨.effectExpr (returnBody ctl inner) env,kp,m⟩ none
      ⟨.effectExpr bind env,ke,m⟩ :=
    .next (by simp [returnBody, bind, box, ke, requestAux, awaitsScheduling]) (pEffect _ _)
  have result : MemoryTrace.Step file labels false ⟨.effectExpr bind env,ke,m⟩ none
      ⟨.effectExpr box env,kr,m⟩ :=
    .next (by simp [bind, kr, requestAux, awaitsScheduling]) (pEffect _ _)
  have bound : MemoryTrace.Step file labels false ⟨.effectExpr box env,kr,m⟩ none
      ⟨.effectExpr inner env,k,m⟩ := .next (by simp [box, k, requestAux, awaitsScheduling]) (pEffect _ _)
  have go := loadLink r.load file labels env k (lookup_one r.globalKey) r.pointerKey held
  let read := {loadFocused r.load m with lastUsed := some id}
  let v := specified value
  let a : Access := ⟨k.findSome? (fun | .excluded n => some n | _ => none),[],false,addr,4⟩
  let current := extendEnv [(ctl.result,v)] env
  have pop : MemoryTrace.Step file labels false ⟨.value v,.annotations [a] :: k,read⟩ none
      ⟨.value v,kr,read⟩ := .next (by simp [k, requestAux, awaitsScheduling]) (pValue _)
  have toRun : MemoryTrace.Step file labels false ⟨.value v,kr,read⟩ none
      ⟨.effectExpr (ctl.transfer () ()) current,ke,read⟩ :=
    .next (by simp [kr, current, v, specified, BodyRead.Wrapper.Control.resultPattern,
      matchPattern, requestAux, awaitsScheduling]) (pEffect _ _)
  let runStack := Frame.runLabel ctl.runLabel [] [] current :: ke
  let focused := SeqReach.focusMemory ctl.ann.transfer read
  have transfer : Local file labels false ⟨.effectExpr (ctl.transfer () ()) current,ke,read⟩ []
      ⟨.pureExpr (ctl.conversion () ()) current,runStack,focused⟩ := by
    apply localFocus file labels ctl.ann.transfer (pPure _ _)
    simp [BodyRead.Wrapper.Control.transfer, runStack, requestAux, awaitsScheduling, SeqReach.focusMemory]
    rfl
  have checked : isConvLoadedInt file ctl.converter = true := by
    have loaded := (Bool.and_eq_true_iff.mp runtime).1
    unfold isConvLoadedInt at loaded ⊢
    have eq : lookupFun file ctl.converter = lookupFun file c.projection.converter := by
      simp only [lookupFun, Map.lookup]
      rw [show MapKey.key ctl.converter = MapKey.key c.projection.converter from r.converterKey]
    rwa [eq]
  have eval : Evals file (tagsOf file focused) current (ctl.conversion () ()) v :=
    convLoadedInt_eval checked fits (.cons .val (.cons (.sym (lookup_one r.resultKey)) .nil))
  have convert := Silmaril.Compile.Core.PureArena.localTraceSound file _ eval labels runStack focused rfl
  let savedEnv := extendEnv [(ctl.saved,v)] current
  have jump : MemoryTrace.Step file labels false ⟨.value v,runStack,focused⟩ none
      ⟨.effectExpr (ctl.savedBody ()) savedEnv,[boundary],focused⟩ := by
    apply MemoryTrace.Step.next _ (pEffect _ _)
    simp [runStack, ke, kp, boundary, savedEnv, requestAux, awaitsScheduling, requestJump, hasBoundary,
      Dynamics.jump, jumpDestination, procedureContext]
    rw [show (Map.ofList (saves e.body).reverse : Labels).lookup ctl.runLabel =
      some ([ctl.saved],ctl.savedBody ()) from savedLabels r arms]
    rfl
  let last := SeqReach.focusMemory ctl.ann.savedBody focused
  have saved : Local file labels false ⟨.effectExpr (ctl.savedBody ()) savedEnv,[boundary],focused⟩ []
      ⟨.value v,[boundary],last⟩ := effectPureLocal file labels ctl.ann.savedBody (fun _ => .sym (lookup_one r.savedKey))
  have ret : MemoryTrace.Step file labels false ⟨.value v,[boundary],last⟩ none ⟨.value v,[],last⟩ :=
    .next (by simp [boundary, requestAux, awaitsScheduling]) (pValue _)
  have front := (Local.single start).silentTail epilogue |>.silentTail result |>.silentTail bound
  have back := ((Local.single pop).silentTail toRun).trans
    (transfer.trans ((convert.silentTail jump).trans (saved.silentTail ret)))
  have hLast : Mem.Concrete.InitializedInt.Holds last id addr value := by
    dsimp only [last, focused, read, loadFocused]
    rw [SeqReach.focusMemory_shape ctl.ann.savedBody, SeqReach.focusMemory_shape ctl.ann.transfer,
      SeqReach.focusMemory_shape r.load.loadAnn, SeqReach.focusMemory_shape r.load.pureAnn]
    exact ⟨held.aligned, ⟨held.live.alive,held.live.found⟩,held.bounded,held.bytes,held.plain⟩
  exact ⟨last,(go.pre front).post back,hLast⟩

theorem returnTerminalProof (file : Program) (labels : Labels) (value : Int) (m : Mem.Concrete.State) :
    Run file labels ⟨.value (specified value),[],m⟩ [] (definedReturn value m) := by
  have endTr : (lts file labels).Tr ⟨.value (specified value),[],m⟩ (.terminal (.defined (specified value)))
      (definedReturn value m) := by
    apply Dynamics.Step.respond (by intro o h; cases h)
    simpa [request, requestAux, awaitsScheduling, definedReturn] using
      (Respond.end_ (mem := m) (o := .defined (specified value)))
  exact ⟨_,.stepL endTr .refl,rfl⟩

theorem SelectedReturn.tracesReturnProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr old value : Int}
    (held : Mem.Concrete.InitializedInt.Holds m id addr value) (fits : IsInt value)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ final, Run file labels (s.afterArm base m id addr old) ["Load"] (definedReturn value final) ∧
      Mem.Concrete.InitializedInt.Holds final id addr value := by
  obtain ⟨last,link,h⟩ := r.linkReturnProof arms file labels base held fits runtime
  exact ⟨last,link.local.sound.trans (returnTerminalProof file labels value last),h⟩

/-- Chosen-schedule adequacy from actual erased entry to the defined Raw
ending. The single store transition is exposed inside the same trace split. -/
theorem SelectedReturn.entryToReturnProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr old : Int}
    (held : Mem.Concrete.InitializedInt.Holds m id addr old)
    (comparisonFits : IsInt c.reader.compare)
    (storeFits : IsInt (arms (old == c.reader.compare)).arm.literal)
    (integerRuntime : isConvInt file c.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    let value := (if old == c.reader.compare then c.reader.yes else c.reader.no).literal
    ∃ final before after, Mem.Concrete.InitializedInt.Holds final id addr value ∧
      Run file labels (e.entry base m id addr) ["Load"] before ∧
      (lts file labels).Tr before (.memory "Store") after ∧ ArmCommit addr value before after ∧
      Run file labels after ["Load"] (definedReturn value final) ∧
      Run file labels (e.entry base m id addr) ["Load", "Store", "Load"] (definedReturn value final) := by
  dsimp only
  let arm := arms (old == c.reader.compare)
  obtain ⟨written,before,after,footprint,front,store,commit,back⟩ :=
    arm.tracesStore file labels base held comparisonFits storeFits integerRuntime loadedRuntime
  obtain ⟨final,ret,hfinal⟩ := r.tracesReturnProof arms file labels base footprint storeFits loadedRuntime
  have tailRun := back.trans ret
  have single : Run file labels before ["Store"] after := ⟨_, .stepL store .refl, rfl⟩
  have whole := front.trans (single.trans tailRun)
  rw [arm.literal] at commit tailRun whole hfinal
  exact ⟨final,before,after,hfinal,front,store,commit,tailRun,whole⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
