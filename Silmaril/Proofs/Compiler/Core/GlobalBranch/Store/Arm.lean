module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Store.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Store.Lift
import Silmaril.Cerberus.Core.MemoryTrace.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics Core.PureEval Mem.Concrete MemoryTrace IntSlot
open Silmaril.Compile.Core.Verified.ConvInt

private theorem callKey (file : Program) (f g : Sym) (key : f.key = g.key)
    (runtime : isConvLoadedInt file g = true) : isConvLoadedInt file f = true := by
  unfold isConvLoadedInt at *
  have same : lookupFun file f = lookupFun file g := by
    change f.key = g.key at key
    have mapKey : MapKey.key f = MapKey.key g := key
    simp only [lookupFun, Map.lookup]
    rw [mapKey]
  rwa [same]

private theorem checkedLoadedEval (file : Program) (tags : Tags) (env : Env) {f b : Sym} {n : Int}
    (rt : isConvLoadedInt file f = true) (fits : IsInt n)
    (found : ∀ z, z.key = b.key → env.lookup z = some (specified n))
    {p : PE} (ok : checkedLoaded f b p = true) : Evals file tags env p (specified n) := by
  unfold checkedLoaded at ok
  split at ok
  · have eq := Bool.and_eq_true_iff.mp ok
    apply convLoadedInt_eval (callKey file _ _ (beq_iff_eq.mp eq.1) rt) fits
    exact .cons .val (.cons (.sym (found _ (beq_iff_eq.mp eq.2))) .nil)
  · contradiction

/-- A check on the exact expression executed, not merely on the Raw label. -/
theorem CheckedArm.occurrenceProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {taken : Bool}
    (a : CheckedArm s taken) :
    CoreActionMetadata.occurrences (armRoot taken) (if taken then s.spine.yes else s.spine.no) =
      [(storePath (c := c) taken, a.arm.action)] := by
  have site := s.armSite taken
  change sites 128 (armRoot taken) (if taken then s.spine.yes else s.spine.no) =
    some [(storePath (c := c) taken, .neg, .store .na)] at site
  rw [← a.actual] at site ⊢
  have hp : armRoot taken ++ [0,0,1,0] = storePath (c := c) taken := by
    change some [(armRoot taken ++ [0,0,1,0], Preexec.Polarity.neg, ConcreteRC11.Form.store .na)] = _ at site
    exact congrArg (fun xs : Option (List SourceRow) => xs.map (List.map Prod.fst)) site |> Option.some.inj |> List.cons.inj |> And.left
  simp only [← hp]
  cases taken <;> simp [CoreActionMetadata.occurrences, armRoot, CoreAdapter.child, ArmSpine.body,
    ArmSpine.bind, ArmSpine.arena, ArmSpine.join, ArmSpine.store, ArmSpine.result, ArmSpine.tail, Interleave.literal]

private theorem focusHolds (ann : List Annot) {m : Mem.Concrete.State} {id addr n : Int}
    (h : InitializedInt.Holds m id addr n) : InitializedInt.Holds (SeqReach.focusMemory ann m) id addr n := by
  rw [SeqReach.focusMemory_shape]
  exact h.location _

private theorem pEffect (e : EE) (env : Env) : Interleave.Plain (.effectExpr e env) :=
  ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
private theorem pValue (v : Val) : Interleave.Plain (.value v) :=
  ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩

/-- A split at the unique committed Store, including the discarded converted
assignment result. The endpoint is immediately before the post-branch frame. -/
theorem CheckedArm.run {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {taken : Bool}
    (a : CheckedArm s taken) (file : Program) (labels : Labels) (env : Env) (k : List Frame)
    {m : Mem.Concrete.State} {id addr old : Int}
    (global : env.lookup a.arm.globalRef = some (.object (.pointer (.allocated id addr))))
    (held : InitializedInt.Holds m id addr old) (fits : IsInt a.arm.literal)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ written before after, InitializedInt.Holds written id addr a.arm.literal ∧
      Run file labels ⟨.effectExpr (if taken then s.spine.yes else s.spine.no) env,k,m⟩ [] before ∧
      (lts file labels).Tr before (.memory "Store") after ∧ ArmCommit addr a.arm.literal before after ∧
      Run file labels after [] ⟨.value .unit,k,written⟩ ∧
      LinkedStep file labels id addr (.write a.arm.literal fits) old
        ⟨.effectExpr (if taken then s.spine.yes else s.spine.no) env,k,m⟩ ⟨.value .unit,k,written⟩ := by
  let b := a.arm
  let disc : Pattern Sym := .mk a.discardAnn (.base (none,.loaded .integer))
  let outer := Frame.strongBind disc b.tail env :: k
  let kb := Frame.bound :: outer
  let stack := Frame.effectBind b.binding b.join env :: kb
  let ptr : Val := .object (.pointer (.allocated id addr))
  let val := specified b.literal
  let env' := extendEnv [(b.pointerBinder,ptr),(b.valueBinder,val)] env
  have begin : Local file labels false ⟨.effectExpr (b.body a.discardAnn) env,k,m⟩ []
      ⟨.effectExpr b.arena env,stack,m⟩ := by
    have a₁ : MemoryTrace.Step file labels false ⟨.effectExpr (b.body a.discardAnn) env,k,m⟩ none
        ⟨.effectExpr (.mk b.boundAnn (.bound b.bind)) env,outer,m⟩ :=
      .next (by simp [ArmSpine.body, outer, disc, requestAux, awaitsScheduling]) (pEffect _ _)
    have a₂ : MemoryTrace.Step file labels false ⟨.effectExpr (.mk b.boundAnn (.bound b.bind)) env,outer,m⟩ none
        ⟨.effectExpr b.bind env,kb,m⟩ := .next (by simp [kb, requestAux, awaitsScheduling]) (pEffect _ _)
    have a₃ : MemoryTrace.Step file labels false ⟨.effectExpr b.bind env,kb,m⟩ none
        ⟨.effectExpr b.arena env,stack,m⟩ := .next (by simp [ArmSpine.bind, stack, requestAux, awaitsScheduling]) (pEffect _ _)
    exact (Local.single a₁).silentTail a₂ |>.silentTail a₃
  let mid := SeqReach.focusMemory b.literalEffectAnn m
  let ready := SeqReach.focusMemory b.pointerEffectAnn mid
  have right : Task file labels false ⟨.effectExpr b.literalOperand env,[],m⟩ [] val [] mid :=
    ⟨[], effectPureLocal file labels b.literalEffectAnn (fun _ => .val), rfl⟩
  have left : Task file labels false ⟨.effectExpr b.pointerOperand env,[],mid⟩ [] ptr [] ready :=
    ⟨[], effectPureLocal file labels b.pointerEffectAnn (fun _ => .sym global), rfl⟩
  have tasks : Tasks file labels false stack (Interleave.unseqTasks [b.pointerOperand,b.literalOperand] env)
      m [] [(0,ptr,[]),(1,val,[])] ready := by
    refine .snoc (a := []) (b := []) (first := mid) ?_ (.snoc (ts := []) (a := []) (b := []) (first := ready) ?_ .nil)
    · simpa [Interleave.taskFlag, controlHasCCall, ArmSpine.pointerOperand, hasCCall] using right
    · exact left
  have ar := MemoryTrace.unseq file labels (ann := b.arenaAnn) tasks (by simp)
  have bind : MemoryTrace.Step file labels false ⟨.value (.tuple [ptr,val]),.annotations [] :: stack,ready⟩ none
      ⟨.effectExpr b.join env',.annotations [] :: kb,ready⟩ :=
    .next (by simp [requestAux, awaitsScheduling, stack, b, ArmSpine.binding, matchPattern, matchPatterns, env', ptr, val, specified]) (pEffect _ _)
  have toStore : MemoryTrace.Step file labels false ⟨.effectExpr b.join env',.annotations [] :: kb,ready⟩ none
      ⟨.effectExpr b.store env',.effectBind b.joinPat b.result env' :: .annotations [] :: kb,ready⟩ :=
    .next (by simp [ArmSpine.join, requestAux, awaitsScheduling]) (pEffect _ _)
  have pre := begin.trans (ar.silentTail bind |>.silentTail toStore)
  have loaded : isConvLoadedInt file c.projection.converter = true :=
    (Bool.and_eq_true_iff.mp runtime).1
  have ptrFound : env'.lookup b.ptr = some ptr :=
    lookup_one (env := extendEnv [(b.valueBinder,val)] env) a.pointerKey
  have valFound : ∀ z, z.key = b.valueBinder.key → env'.lookup z = some val := by
    intro z key
    change (extendEnv [(b.pointerBinder,ptr)] (extendEnv [(b.valueBinder,val)] env)).lookup z = some val
    rw [lookup_one_other (fun bad => a.distinct (bad.symm.trans key))]
    exact lookup_one key
  obtain ⟨written,hw,front,store,commit,back,link⟩ := liftedStoreSplit file labels env' ready b.storeAnn b.objectAnn b.joinPatAnn
    b.loc b.ty b.ptrExpr b.storeValue b.result env' outer (focusHolds _ (focusHolds _ held)) fits
    (fun _ => .val) (fun _ => .sym ptrFound) (fun mem => checkedLoadedEval file (tagsOf file mem) env' loaded fits valFound a.storeOK)
    (SeqReach.focusMemory b.resultAnn) (fun h => focusHolds _ h) (fun mem frames =>
      effectPureLocal file labels b.resultAnn (env := env') (m := mem) (k := frames)
        (fun mem => checkedLoadedEval file (tagsOf file mem) env' loaded fits valFound a.resultOK))
  have discard : MemoryTrace.Step file labels false ⟨.value val,outer,written⟩ none
      ⟨.effectExpr b.tail env,k,written⟩ := .next
        (by simp [outer, disc, val, specified, requestAux, awaitsScheduling, matchPattern, extendEnv]) (pEffect _ _)
  let finish := SeqReach.focusMemory b.unitAnn written
  have tail : Local file labels false ⟨.effectExpr b.tail env,k,written⟩ [] ⟨.value .unit,k,finish⟩ :=
    effectPureLocal file labels b.unitAnn (fun _ => .val)
  rw [← a.actual]
  have leave := (Local.single discard).trans tail
  exact ⟨finish,_,_,focusHolds _ hw,pre.sound.trans front,store,commit,back.trans leave.sound,
    (link.pre pre).post leave⟩

theorem CheckedArm.linkStoreProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {old : Int}
    (a : CheckedArm s (old == c.reader.compare)) (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr : Int} (held : InitializedInt.Holds m id addr old)
    (fits : IsInt a.arm.literal)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ written, InitializedInt.Holds written id addr a.arm.literal ∧
      LinkedStep file labels id addr (.write a.arm.literal fits) old
        (s.armEntry base m id addr old) (s.afterArm base written id addr old) := by
  let env := extendEnv [(c.projection.global.name, .object (.pointer (.allocated id addr)))] base
  let env₂ := extendEnv [(s.spine.guardSym, Dynamics.boolean (old == c.reader.compare))]
    (extendEnv [(s.spine.condition, specified (if old == c.reader.compare then 0 else 1))] env)
  have global : env₂.lookup a.arm.globalRef = some (.object (.pointer (.allocated id addr))) := by
    dsimp only [env₂]
    rw [lookup_one_other a.notTest, lookup_one_other a.notCondition]
    exact lookup_one a.globalKey
  obtain ⟨written,_,_,hnew,_,_,_,_,link⟩ :=
    a.run file labels env₂ (s.armEntry base m id addr old).stack global held fits runtime
  exact ⟨written,hnew,link⟩

/-- From entry to completion of the selected arm, the guard load precedes the
single actual Store and there are no memory operations after it in the arm. -/
theorem CheckedArm.tracesStoreProof {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {old : Int}
    (a : CheckedArm s (old == c.reader.compare)) (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr : Int} (held : InitializedInt.Holds m id addr old)
    (comparisonFits : IsInt c.reader.compare) (storeFits : IsInt a.arm.literal)
    (integerRuntime : isConvInt file c.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ written before after, InitializedInt.Holds written id addr a.arm.literal ∧
      Run file labels (e.entry base m id addr) ["Load"] before ∧
      (lts file labels).Tr before (.memory "Store") after ∧ ArmCommit addr a.arm.literal before after ∧
      Run file labels after [] (s.afterArm base written id addr old) := by
  obtain ⟨armMem, guard, slot⟩ := s.tracesArm file labels base held comparisonFits integerRuntime
  let entered := s.armEntry base armMem id addr old
  have found {env : Env} {x y : Val}
      (h : env.lookup a.arm.globalRef = some (.object (.pointer (.allocated id addr)))) :
      (extendEnv [(s.spine.guardSym,y)] (extendEnv [(s.spine.condition,x)] env)).lookup a.arm.globalRef =
        some (.object (.pointer (.allocated id addr))) := by
    rw [lookup_one_other a.notTest, lookup_one_other a.notCondition]
    exact h
  let env := extendEnv [(c.projection.global.name, .object (.pointer (.allocated id addr)))] base
  let env₂ := extendEnv [(s.spine.guardSym, Dynamics.boolean (old == c.reader.compare))]
    (extendEnv [(s.spine.condition, specified (if old == c.reader.compare then 0 else 1))] env)
  have global : env₂.lookup a.arm.globalRef = some (.object (.pointer (.allocated id addr))) :=
    found (lookup_one a.globalKey)
  obtain ⟨written,before,after,hnew,front,store,commit,back,_⟩ :=
    a.run file labels env₂ entered.stack global slot storeFits loadedRuntime
  exact ⟨written,before,after,hnew,guard.trans front,store,commit,back⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
