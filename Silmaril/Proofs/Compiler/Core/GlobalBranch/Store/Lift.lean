module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Store.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.Defs
public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Compiler.Core.Source.PureArena.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics Core.PureEval Mem.Concrete MemoryTrace IntSlot

private theorem plainValue (v : Val) : Interleave.Plain (.value v) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainApply (op : Prim) (vs : List Val) : Interleave.Plain (.apply op vs) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainEffect (e : EE) (env : Env) : Interleave.Plain (.effectExpr e env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainPure (p : PE) (env : Env) : Interleave.Plain (.pureExpr p env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

private theorem storeArgs (file : Program) (labels : Labels) (env : Env) (m : Mem.Concrete.State)
    (k : List Frame) (loc : Loc) (t p v : PE) {x y z : Val}
    (ht : Evals file (tagsOf file m) env t x) (hp : Evals file (tagsOf file m) env p y)
    (hv : Evals file (tagsOf file m) env v z) :
    Local file labels false ⟨.effectExpr (.mk [] (.action (.mk .pos (.mk loc () (.store false t p v .na))))) env,k,m⟩ []
      ⟨.apply (.memory .store) [x,y,z],k,m⟩ := by
  let op : Prim := .memory .store
  let kt := Frame.arguments op [] [p,v] env :: k
  let kp := Frame.arguments op [x] [v] env :: k
  let kv := Frame.arguments op [x,y] [] env :: k
  have entry : Local file labels false
      ⟨.effectExpr (.mk [] (.action (.mk .pos (.mk loc () (.store false t p v .na))))) env,k,m⟩ []
      ⟨.pureExpr t env,kt,m⟩ :=
    .single (.next (by simp [requestAux, awaitsScheduling, arguments, kt, op]) (plainPure _ _))
  have et := Silmaril.Compile.Core.PureArena.localTraceSound file _ ht labels kt m rfl
  have ep := Silmaril.Compile.Core.PureArena.localTraceSound file _ hp labels kp m rfl
  have ev := Silmaril.Compile.Core.PureArena.localTraceSound file _ hv labels kv m rfl
  have toP : MemoryTrace.Step file labels false ⟨.value x,kt,m⟩ none ⟨.pureExpr p env,kp,m⟩ :=
    .next (by simp [requestAux, awaitsScheduling, kt, kp]) (plainPure _ _)
  have toV : MemoryTrace.Step file labels false ⟨.value y,kp,m⟩ none ⟨.pureExpr v env,kv,m⟩ :=
    .next (by simp [requestAux, awaitsScheduling, kp, kv]) (plainPure _ _)
  have applyOp : MemoryTrace.Step file labels false ⟨.value z,kv,m⟩ none ⟨.apply op [x,y,z],k,m⟩ :=
    .next (by simp [requestAux, awaitsScheduling, kv]) (plainApply _ _)
  exact entry.trans ((et.silentTail toP).trans ((ep.silentTail toV).trans (ev.silentTail applyOp)))

open Interleave

private theorem driveSilent (file : Program) (labels : Labels) (done : List (Nat × (Val × List Access)))
    (k : List Frame) {s t : Dynamics.State} (run : Local file labels false s [] t)
    (notFinished : Unfinished t) :
    Local file labels false ⟨.interleave done [(0,s.control,s.stack)],k,s.memory⟩ []
      ⟨.interleave done [(0,t.control,t.stack)],k,t.memory⟩ := by
  have hp : Pending [] 0 := by constructor <;> simp
  have loop {s t : Dynamics.State} {ev : List String} (run : Local file labels false s ev t)
      (silent : ev = []) (notFinished : Unfinished t) :
      Local file labels false ⟨.interleave done [(0,s.control,s.stack)],k,s.memory⟩ []
        ⟨.interleave done [(0,t.control,t.stack)],k,t.memory⟩ := by
    induction run with
    | refl => exact .refl
    | head step rest ih =>
      rename_i s u _ name ev
      have unfinished : Unfinished s := by
        rcases unfinished_or_finished s with h | ⟨v,xs,hc,hk⟩
        · exact h
        · obtain ⟨c,frames,m⟩ := s
          change c = .value v at hc
          subst c
          obtain ⟨hv,ha,_⟩ := finished_reaches file labels hk (Local.head step rest).forget
          have impossible := (notFinished v hv).symm.trans ha
          cases impossible
      have go : Local file labels false ⟨.interleave done [(0,s.control,s.stack)],k,s.memory⟩ []
          ⟨.interleave done [(0,u.control,u.stack)],k,u.memory⟩ := by
        cases step with
        | next hr hc =>
          exact .single (.choose (requestAux_drive_next file labels hp _ done _ _ _ _ k false unfinished hr hc)
            (plain_interleave _ _))
        | choose hr hc =>
          exact .single (.choose (requestAux_drive_choose file labels hp _ done _ _ _ _ k false unfinished hr hc)
            (plain_interleave _ _))
        | update hr =>
          exact .head (.choose (requestAux_drive_update file labels hp _ _ done _ _ _ _ k false unfinished hr)
            (plain_commitUpdate _ _)) (.single (.update (requestAux_commitUpdate file labels _ _ _ k false)))
        | memory => simp at silent
      exact go.trans (ih (List.append_eq_nil_iff.mp silent).2 notFinished)
  exact loop run rfl notFinished


/-- Ready-state identity for the actual commit produced by completing the
positive projection of a particular negative action. -/
def storeCommit (k : List Frame) (m written : Mem.Concrete.State) (addr value : Int) (token : Nat) : Dynamics.State :=
  ⟨.commitMemory "Store" written (.interleave [(1,specified value,[])]
    [(0,.value .unit,[.annotations [⟨some token,[],true,addr,4⟩], .excluded token])]),k,m⟩

theorem liftedStoreSplit (file : Program) (labels : Labels) (env : Env) (m : Mem.Concrete.State)
    (effectAnn typeAnn patAnn : List Annot) (loc : Loc) (t p v : PE) (rhs : EE)
    (saved : Env) (outer : List Frame) {id addr old value : Int}
    (held : InitializedInt.Holds m id addr old) (fits : IntRange value)
    (ht : ∀ m', Evals file (tagsOf file m') env t (.ctype (Mem.Concrete.intType typeAnn)))
    (hp : ∀ m', Evals file (tagsOf file m') env p (.object (.pointer (.allocated id addr))))
    (hv : ∀ m', Evals file (tagsOf file m') env v (specified value))
    (resumeMemory : Mem.Concrete.State → Mem.Concrete.State)
    (preserved : ∀ {m'}, InitializedInt.Holds m' id addr old → InitializedInt.Holds (resumeMemory m') id addr old)
    (hr : ∀ m' k, Local file labels false ⟨.effectExpr rhs saved,k,m'⟩ []
      ⟨.value (specified value),k,resumeMemory m'⟩) :
    let start : EE := .mk effectAnn (.action (.mk .neg (.mk loc () (.store false t p v .na))))
    let focused := SeqReach.focusMemory effectAnn m
    let token := focused.nextExcluded
    let fresh := {focused with nextExcluded := token+1}
    let k := .liftedResult :: .bound :: outer
    ∃ written, InitializedInt.Holds written id addr value ∧
      let after : Dynamics.State := ⟨(.interleave [(1,specified value,[])] [(0,.value .unit,
          [.annotations [⟨some token,[],true,addr,4⟩], .excluded token])]), k, written⟩
      Run file labels ⟨.effectExpr start env,.effectBind (.mk patAnn (.base (none,.unit))) rhs saved :: .annotations [] :: .bound :: outer,m⟩ []
        (storeCommit k (resumeMemory fresh) written addr value token) ∧
      (lts file labels).Tr (storeCommit k (resumeMemory fresh) written addr value token) (.memory "Store") after ∧
      ArmCommit addr value (storeCommit k (resumeMemory fresh) written addr value token) after ∧
      Run file labels after [] ⟨.value (specified value), outer, written⟩ ∧
      LinkedStep file labels id addr (.write value fits) old
        ⟨.effectExpr start env,.effectBind (.mk patAnn (.base (none,.unit))) rhs saved :: .annotations [] :: .bound :: outer,m⟩
        ⟨.value (specified value), outer, written⟩ := by
  dsimp only
  let start : EE := .mk effectAnn (.action (.mk .neg (.mk loc () (.store false t p v .na))))
  let positive : EE := .mk [] (.action (.mk .pos (.mk loc () (.store false t p v .na))))
  let focused := SeqReach.focusMemory effectAnn m
  let token := focused.nextExcluded
  let fresh := {focused with nextExcluded := token+1}
  let ready := resumeMemory fresh
  let inner := Frame.effectBind (.mk patAnn (.base (none,.unit))) rhs saved
  let k := Frame.liftedResult :: .bound :: outer
  let done : List (Nat × (Val × List Access)) := [(1,specified value,[])]
  let exc := [Frame.excluded token]
  let operands : List Val := [.ctype (Mem.Concrete.intType typeAnn),.object (.pointer (.allocated id addr)),specified value]
  let prim := Control.apply (.memory .store) operands
  have startStep : Local file labels false ⟨.effectExpr start env,inner :: .annotations [] :: .bound :: outer,m⟩ []
      ⟨.interleave [] [(0,.effectExpr positive env,exc),(1,.value .unit,[inner,.annotations []])],k,fresh⟩ := by
    apply Local.single (ev := none)
    apply MemoryTrace.Step.update
    simp [start, positive, inner, k, exc, fresh, token, focused, requestAux, awaitsScheduling,
      liftAction, excludePath, excludeFrames, SeqReach.focusMemory]
    repeat' first | apply And.intro | rfl
  have hfocus : InitializedInt.Holds focused id addr old := by
    unfold focused SeqReach.focusMemory
    split
    · split
      · exact held
      · exact held.location _
    · exact held
  have hfresh : InitializedInt.Holds fresh id addr old := by
    exact ⟨hfocus.aligned, ⟨hfocus.live.alive, hfocus.live.found⟩, hfocus.bounded, hfocus.bytes, hfocus.plain⟩
  let tags : Tags := tagsOf file ready
  obtain ⟨written, result, hnew⟩ := InitializedInt.store tags typeAnn ready id addr value (preserved hfresh).aligned (preserved hfresh).live fits
  have access : accessTyped tags ready (Mem.Concrete.intType typeAnn) (.allocated id addr) = .ok (id,addr,4) :=
    (preserved hfresh).access tags typeAnn
  refine ⟨written, hnew, ?_⟩
  have args := driveSilent file labels done k (storeArgs file labels env ready exc loc t p v (ht ready) (hp ready) (hv ready))
      (by intro v hv; cases hv)
  have pend : Pending [] 0 := by constructor <;> simp
  have req : requestAux file labels ready prim exc false = .memory "Store" written (.value .unit)
      (.annotations [⟨some token,[],true,addr,4⟩] :: exc) := by
    simp [tags, tagsOf, Mem.Concrete.intType] at access result
    simp [prim, operands, exc, specified, Mem.Concrete.intType, Dynamics.intType, requestAux,
      awaitsScheduling, memoryRequest, toMemory, objectMemory, Mem.Concrete.unatomic, result, access]
  have unfoldCommit := requestAux_drive_memory file labels pend ready written done "Store" prim (.value .unit)
    exc _ k false (by intro v hv; cases hv) req
  have front : Local file labels false
      ⟨.effectExpr start env,inner :: .annotations [] :: .bound :: outer,m⟩ []
      (storeCommit k ready written addr value token) := by
    let ts : List (Nat × (Control × List Frame)) := [(0,.effectExpr positive env,exc)]
    have pending : Pending ts 1 := by constructor <;> simp [ts, exc, activeCall]
    have resume : Task file labels (taskFlag false k ts) ⟨.value .unit,[inner,.annotations []],fresh⟩ []
        (specified value) [] ready := by
      have flag : taskFlag false k ts = false := by simp [taskFlag, ts, exc, controlHasCCall, positive, hasCCall]
      rw [flag]
      refine ⟨[.annotations []], .head (.next ?_ (plainEffect _ _)) (hr fresh [.annotations []]), rfl⟩
      simp [requestAux, awaitsScheduling, inner, matchPattern, extendEnv]
    have resumed := driveLast file labels pending (done := []) resume
    exact ((startStep.trans resumed).trans args |>.silentTail
      (.choose unfoldCommit (plain_commitMemory _ _ _)))
  let a : Access := ⟨some token,[],true,addr,4⟩
  let after : Dynamics.State := ⟨.interleave done [(0,.value .unit,[.annotations [a],.excluded token])],k,written⟩
  have step : (lts file labels).Tr (storeCommit k ready written addr value token) (.memory "Store") after := by
    apply Dynamics.Step.respond (by intro o ho; cases ho)
    simp [storeCommit, request, requestAux, awaitsScheduling, after, done, a]
    exact Respond.memory
  have back : Local file labels false after [] ⟨.value (specified value),outer,written⟩ := by
    let result : List (Nat × (Val × List Access)) := [(0,.unit,[a]),(1,specified value,[])]
    have finish : Task file labels (taskFlag false k []) ⟨.value .unit,[.annotations [a],.excluded token],written⟩
        [] .unit [a] written := by
      refine ⟨[.annotations [a]], .single (.next ?_ (plainValue _)), rfl⟩
      simp [requestAux, awaitsScheduling, taskFlag]
    have pending : Pending [] 0 := by constructor <;> simp
    have drive := driveLast file labels pending (done := done) finish
    have noRace : NoRace result := by
      intro x hx y hy different u hu v hv
      simp [result] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    have endArena : MemoryTrace.Step file labels false ⟨.interleave result [],k,written⟩ none
        ⟨.value (.tuple [.unit,specified value]), .annotations [a] :: k, written⟩ :=
      .next (requestAux_end file labels written result k false noRace (by simp [result])) (plainValue _)
    have strip : MemoryTrace.Step file labels false
        ⟨.value (.tuple [.unit,specified value]), .annotations [a] :: k, written⟩ none
        ⟨.value (specified value),.annotations [a] :: .bound :: outer,written⟩ :=
      .next (by simp [requestAux, awaitsScheduling, k]) (plainValue _)
    have exit : MemoryTrace.Step file labels false
        ⟨.value (specified value),.annotations [a] :: .bound :: outer,written⟩ none
        ⟨.value (specified value),outer,written⟩ :=
      .next (by simp [requestAux, awaitsScheduling]) (plainValue _)
    exact drive.silentTail endArena |>.silentTail strip |>.silentTail exit
  have leaf : Routed file labels id addr (.write value fits) old
      ⟨prim,exc,ready⟩ ⟨.value .unit,.annotations [a] :: exc,written⟩ :=
    .primitive (ann := typeAnn) (preserved hfresh) (.memory req) hnew
  have selected : MemoryTrace.Step file labels false ⟨.interleave done [(0,prim,exc)],k,ready⟩ none
      (storeCommit k ready written addr value token) := .choose unfoldCommit (plain_commitMemory _ _ _)
  exact ⟨front.sound,step,⟨token,rfl,rfl,rfl⟩,back.sound,_,_,front,
    .commit (i := 0) (pending := []) leaf selected,back⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
