module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
import Silmaril.Compiler.Core.Source.PureArena.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Pure
public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Cerberus.Core.SeqReach.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms

public section
namespace Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard

open Silmaril.Cerberus Core Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
open Silmaril.Compile.Core.Verified.ConvInt
open Interleave MemoryTrace IntSlot

/-- After the supplied operand tasks actually run in the arena, use the real
weak frame, retaining their access annotations and resulting memory. -/
theorem bindRoutedArena {ci : Sym} (s : PairStage ci) (file : Program) (labels : Labels)
    {env : Env} {m mid m' : Mem.Concrete.State} {k ks : List Frame} {x y old id addr : Int} {xs : List Access}
    (right : Task file labels false ⟨.effectExpr s.right env, [], m⟩ [] (specified y) [] mid)
    (left : LinkedStep file labels id addr .read old ⟨.effectExpr s.left env,[],mid⟩ ⟨.value (specified x),ks,m'⟩)
    (idle : controlHasCCall (.effectExpr s.left env) [] = false)
    (access : annotationsOnly ks = some xs) (reads : ∀ a ∈ xs, a.write = false) :
    LinkedStep file labels id addr .read old ⟨.effectExpr s.body env, k, m⟩
      ⟨.effectExpr (.mk s.pureAnn (.pure s.tail)) (extendEnv [(s.lhs,specified x),(s.rhs,specified y)] env),
        .annotations xs :: k, m'⟩ := by
  let finish : EE := .mk s.pureAnn (.pure s.tail)
  let stack := .effectBind s.binding finish env :: k
  have enter : requestAux file labels m (.effectExpr s.body env) k false =
      .next (.effectExpr (.mk s.arenaAnn (.unseq [s.left,s.right])) env) stack := by
    simp [PairStage.body, requestAux, awaitsScheduling, stack, finish]
  let pending : List (Nat × (Control × List Frame)) := [(0,.effectExpr s.left env,[])]
  have hp : Pending pending 1 := ⟨by simp [pending], by
    intro t ht
    simp [pending] at ht
    subst t
    exact activeCall_effectExpr _ _⟩
  have flag : taskFlag false stack pending = false := by simp [taskFlag, pending, idle]
  have rhs : Local file labels false
      ⟨.interleave [] (unseqTasks [s.left,s.right] env),stack,m⟩ []
      ⟨.interleave [(1,specified y,[])] pending,stack,mid⟩ :=
    driveLast file labels hp (flag.symm ▸ right)
  have hp₀ : Pending [] 0 := by constructor <;> simp
  have lhs := left.drive (k := stack) (done := [(1,specified y,[])]) hp₀
    (show taskFlag false stack [] = false by simp [taskFlag]) access
  let out : List (Nat × (Val × List Access)) := [(0,specified x,xs),(1,specified y,[])]
  have safe : NoRace out := noRace_of_reads (by
    intro t ht a ha
    simp only [out, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact reads a ha
    · simp at ha)
  have finishArena : MemoryTrace.Step file labels false ⟨.interleave out [],stack,m'⟩ none
      ⟨.value (.tuple [specified x,specified y]),.annotations xs :: stack,m'⟩ := by
    refine MemoryTrace.Step.next ?_ ⟨(fun _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
    simpa [out] using requestAux_end file labels m' out stack false safe (by simp [out])
  have resume : requestAux file labels m' (.value (.tuple [specified x,specified y]))
      (.annotations xs :: stack) false =
      .next (.effectExpr finish (extendEnv [(s.lhs,specified x),(s.rhs,specified y)] env))
        (.annotations xs :: k) := by
    simp [requestAux, awaitsScheduling, stack, finish, s.matchPair]
  have plain (e : EE) (en : Env) : Interleave.Plain (.effectExpr e en) :=
    ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  have setup := (Local.single (.next enter (plain _ _))).silentTail
    (.next (requestAux_unseq file labels m s.arenaAnn [s.left,s.right] env stack false) (plain_interleave _ _))
  exact (LinkedStep.pre (setup.trans rhs) lhs).post
    ((Local.single finishArena).silentTail (.next resume (plain _ _)))

private theorem plainEffect (b : EE) (env : Env) : Plain (.effectExpr b env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainPure (b : PE) (env : Env) : Plain (.pureExpr b env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainApply (p : Prim) (vs : List Val) : Plain (.apply p vs) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainValue (v : Val) : Plain (.value v) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

theorem localFocus (file : Program) (labels : Labels) (ann : List Annot)
    {m : Mem.Concrete.State} {c c' : Control} {k k' : List Frame} (plain : Plain c')
    (req : requestAux file labels m c k false =
      if (SeqReach.focusMemory ann m).currentLocation == m.currentLocation then .next c' k'
      else .next (.setLocation (SeqReach.focusMemory ann m).currentLocation c') k') :
    Local file labels false ⟨c,k,m⟩ [] ⟨c',k',SeqReach.focusMemory ann m⟩ := by
  by_cases h : (SeqReach.focusMemory ann m).currentLocation == m.currentLocation
  · have eq := beq_iff_eq.mp h
    have hm : SeqReach.focusMemory ann m = m := by rw [SeqReach.focusMemory_shape, eq]
    rw [hm]
    exact .single (.next (by simpa [h] using req) plain)
  · refine .head (.next (by simpa [h] using req) ?_) (.single (.update ?_))
    · exact ⟨(fun _ e => nomatch e), (fun _ _ _ e => nomatch e)⟩
    · rw [SeqReach.focusMemory_shape]
      simp [requestAux, awaitsScheduling]

theorem parseLoad_eq {e : EE} {s : BodyRead.Load} (checked : parseLoad e = some s) : loadTaskExpr s = e := by
  unfold parseLoad at checked
  split at checked
  · cases checked; rfl
  · cases checked

theorem loadLinked (s : BodyRead.Load) (file : Program) (labels : Labels) (env : Env) (k : List Frame)
    {m : Mem.Concrete.State} {id addr value : Int}
    (global : env.lookup s.globalRef = some (.object (.pointer (.allocated id addr))))
    (key : s.pointer.key = s.binder.key) (initialized : Mem.Concrete.InitializedInt.Holds m id addr value) :
    LinkedStep file labels id addr .read value ⟨.effectExpr (loadTaskExpr s) env, k, m⟩
      ⟨.value (specified value), .annotations [⟨k.findSome? (fun | .excluded n => some n | _ => none),
        [], false, addr, 4⟩] :: k, {loadFocused s m with lastUsed := some id}⟩ := by
  let lit : PE := .mk s.ctypeAnn () (.val (.ctype (Mem.Concrete.intType s.objectAnn)))
  let arg : PE := .mk s.pointerAnn () (.sym s.pointer)
  let action : EE := .mk s.loadAnn (.action (.mk .pos (.mk s.actionLoc () (.load lit arg .na))))
  let left : PE := .mk s.globalAnn () (.sym s.globalRef)
  let v : Val := .object (.pointer (.allocated id addr))
  let ty : Val := .ctype (Mem.Concrete.intType s.objectAnn)
  let env' := extendEnv [(s.binder,v)] env
  let middle := SeqReach.focusMemory s.pureAnn m
  let ending := loadFocused s m
  have footprint : Mem.Concrete.InitializedInt.Holds ending id addr value := by
    change Mem.Concrete.InitializedInt.Holds (SeqReach.focusMemory s.loadAnn middle) id addr value
    rw [SeqReach.focusMemory_shape s.loadAnn middle, show middle = {m with currentLocation := middle.currentLocation}
      from SeqReach.focusMemory_shape s.pureAnn m]
    exact (initialized.location _).location _
  have hp : env'.lookup s.pointer = some v := Silmaril.Compile.Core.Verified.ConvInt.lookup_one key
  have first : Local file labels false
      ⟨.effectExpr (.mk s.pureAnn (.pure left)) env, .effectBind s.pattern action env :: k, m⟩ []
      ⟨.pureExpr left env, .diagnosticLocation m.currentLocation :: .effectBind s.pattern action env :: k, middle⟩ := by
    apply localFocus file labels s.pureAnn (plainPure _ _)
    simp [requestAux, awaitsScheduling, SeqReach.focusMemory]
    rfl
  have second : Local file labels false ⟨.effectExpr action env', k, middle⟩ []
      ⟨.pureExpr lit env', .arguments (.memory .load) [] [arg] env' :: k, ending⟩ := by
    apply localFocus file labels s.loadAnn (plainPure _ _)
    simp [action, requestAux, awaitsScheduling, arguments, SeqReach.focusMemory]
    rfl
  let tags : Mem.Concrete.Tags := ⟨file.tagDefs, ending.enumTypes⟩
  have rd := footprint.load tags s.objectAnn
  have ac := footprint.access tags s.objectAnn
  have front : Local file labels false ⟨.effectExpr (loadTaskExpr s) env,k,m⟩ []
      ((Op.read.ready id addr s.objectAnn k).at ending) := by
    refine .head (.next (by simp [loadTaskExpr, left, action, lit, arg, requestAux, awaitsScheduling])
      (plainEffect _ _)) (first.trans ?_)
    refine .head (.next (k' := .diagnosticLocation m.currentLocation :: .effectBind s.pattern action env :: k)
      (by simp [left, requestAux, awaitsScheduling, global, v]) (plainValue v)) ?_
    refine .head (.next (Interleave.requestAux_value_diagnostic file labels middle v m.currentLocation _ false)
      (plainValue v)) ?_
    refine .head (.next (by simp [requestAux, awaitsScheduling, BodyRead.Load.pattern, matchPattern, env', v])
      (plainEffect action env')) (second.trans ?_)
    refine .head (.next (k' := .arguments (.memory .load) [] [arg] env' :: k)
      (by simp [lit, requestAux, awaitsScheduling, runtimeValue, ty]) (plainValue ty)) ?_
    refine .head (.next (k' := .arguments (.memory .load) [ty] [] env' :: k)
      (by simp [requestAux, awaitsScheduling]) (plainPure arg env')) ?_
    refine .head (.next (k' := .arguments (.memory .load) [ty] [] env' :: k)
      (by simp [arg, requestAux, awaitsScheduling, hp]) (plainValue v)) ?_
    exact .single (.next (k' := k) (by simp [requestAux, awaitsScheduling])
      (plainApply (.memory .load) [ty,v]))
  refine ⟨_,_,front,.primitive footprint (.memory ?_) ?_, .refl⟩
  · simp [Op.ready, Op.returned, Op.label, requestAux, awaitsScheduling, memoryRequest,
      tags, rd, ac, fromMemory, ending]
    rfl
  · exact ⟨footprint.aligned, ⟨footprint.live.alive,footprint.live.found⟩,
      footprint.bounded,footprint.bytes,footprint.plain⟩

theorem loadLocal (s : BodyRead.Load) (file : Program) (labels : Labels) (env : Env) (k : List Frame)
    {m : Mem.Concrete.State} {id addr value : Int}
    (global : env.lookup s.globalRef = some (.object (.pointer (.allocated id addr))))
    (key : s.pointer.key = s.binder.key) (initialized : Mem.Concrete.InitializedInt.Holds m id addr value) :
    Local file labels false ⟨.effectExpr (loadTaskExpr s) env, k, m⟩ ["Load"]
      ⟨.value (specified value), .annotations [⟨k.findSome? (fun | .excluded n => some n | _ => none),
        [], false, addr, 4⟩] :: k, {loadFocused s m with lastUsed := some id}⟩ :=
  (loadLinked s file labels env k global key initialized).local

theorem loadTask (s : BodyRead.Load) (file : Program) (labels : Labels) (env : Env)
    {m : Mem.Concrete.State} {id addr value : Int}
    (global : env.lookup s.globalRef = some (.object (.pointer (.allocated id addr))))
    (key : s.pointer.key = s.binder.key) (initialized : Mem.Concrete.InitializedInt.Holds m id addr value) :
    Task file labels false ⟨.effectExpr (loadTaskExpr s) env, [], m⟩ ["Load"] (specified value)
      [⟨none, [], false, addr, 4⟩] {loadFocused s m with lastUsed := some id} :=
  ⟨_, loadLocal s file labels env [] global key initialized, rfl⟩

theorem effectPureLocal (file : Program) (labels : Labels) (ann : List Annot)
    {p : PE} {env : Env} {m : Mem.Concrete.State} {k : List Frame} {v : Val}
    (eval : ∀ mem, Evals file (Core.PureEval.tagsOf file mem) env p v) :
    Local file labels false ⟨.effectExpr (.mk ann (.pure p)) env,k,m⟩ []
      ⟨.value v,k,SeqReach.focusMemory ann m⟩ := by
  have first : Local file labels false ⟨.effectExpr (.mk ann (.pure p)) env,k,m⟩ []
      ⟨.pureExpr p env,.diagnosticLocation m.currentLocation :: k,SeqReach.focusMemory ann m⟩ := by
    apply localFocus file labels ann (plainPure _ _)
    simp [requestAux, awaitsScheduling, SeqReach.focusMemory]
    rfl
  let focused := SeqReach.focusMemory ann m
  have computed := Silmaril.Compile.Core.PureArena.localTraceSound file _ (eval focused) labels
    (.diagnosticLocation m.currentLocation :: k) focused rfl
  exact first.trans (computed.silentTail (.next
    (requestAux_value_diagnostic file labels focused v m.currentLocation k false) (plainValue v)))

private theorem literalTask (file : Program) (labels : Labels) (ea pa : List Annot)
    (v : Value Codec.wireModel) (env : Env) (m : Mem.Concrete.State) :
    ∃ l, Task file labels false ⟨.effectExpr (Interleave.literal ea pa v) env,[],m⟩ []
      (runtimeValue v) [] {m with currentLocation := l} := by
  refine ⟨(SeqReach.focusMemory ea m).currentLocation, [], ?_, rfl⟩
  rw [← SeqReach.focusMemory_shape ea m]
  exact effectPureLocal file labels ea (fun _ => .val)

/-- The actual literal task runs first in the selected schedule; the load task
then reads the original footprint, modulo its diagnostic location. The weak
binder receives the tuple in syntactic order, not scheduler order. -/
theorem tracedInnerArena {ci : Sym} (s : PairStage ci) (load : BodyRead.Load)
    (file : Program) (labels : Labels) (env : Env)
    {m : Mem.Concrete.State} {id addr value cmp : Int} {k : List Frame}
    (operand : parseLoad s.left = some load) (ea pa : List Annot)
    (rhs : s.right = Interleave.literal ea pa (.loaded (.specified (.integer cmp))))
    (global : env.lookup load.globalRef = some (.object (.pointer (.allocated id addr))))
    (key : load.pointer.key = load.binder.key) (initialized : Mem.Concrete.InitializedInt.Holds m id addr value) :
    ∃ l, LinkedStep file labels id addr .read value ⟨.effectExpr s.body env, k, m⟩
      ⟨.effectExpr (.mk s.pureAnn (.pure s.tail))
        (extendEnv [(s.lhs,specified value),(s.rhs,specified cmp)] env),
        .annotations [⟨none, [], false, addr, 4⟩] :: k,
        {loadFocused load {m with currentLocation := l} with lastUsed := some id}⟩ := by
  have source := parseLoad_eq operand
  obtain ⟨l, literalRuns⟩ := literalTask file labels ea pa
    (.loaded (.specified (.integer cmp))) env m
  have lhs := loadLinked load file labels env [] global key (initialized.location l)
  rw [source] at lhs
  rw [← rhs] at literalRuns
  have idle : controlHasCCall (.effectExpr s.left env) [] = false := by
    rw [← source]
    simp [controlHasCCall, loadTaskExpr, hasCCall]
  exact ⟨l, bindRoutedArena s file labels (y := cmp) literalRuns lhs idle rfl (by simp)⟩

/-- Inner arena plus the real pure continuation: a complete task for the
outer comparison. Diagnostic and read-access data are carried through. -/
theorem innerTask {ci global : Sym} {s : PairStage ci} (ready : SelectedLoad s global)
    (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr value : Int}
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : Silmaril.Compile.Core.Verified.ConvInt.IsInt ready.literal)
    (runtime : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file ci = true) :
    let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
    ∃ l, LinkedStep file labels id addr .read value ⟨.effectExpr s.body env, [], m⟩
      ⟨.value (specified (if value == ready.literal then 1 else 0)), .annotations [⟨none, [], false, addr, 4⟩] :: [],
      SeqReach.focusMemory s.pureAnn {loadFocused ready.load {m with currentLocation := l} with lastUsed := some id}⟩ := by
  let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
  have found : env.lookup ready.load.globalRef = some (.object (.pointer (.allocated id addr))) :=
    Silmaril.Compile.Core.Verified.ConvInt.lookup_one ready.globalKey
  obtain ⟨l, arena⟩ := tracedInnerArena s ready.load file labels env (k := []) ready.operand ready.effectAnn ready.pureAnn
    ready.right_eq found ready.pointerKey initialized
  exact ⟨l, arena.post (effectPureLocal file labels s.pureAnn
    (fun _ => evalTail s env runtime initialized.bounded literalFits))⟩

theorem outerToBit {ci global : Sym} {inner : PairStage ci} (ready : SelectedLoad inner global)
    (outer : PairStage ci) (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr value : Int} (k : List Frame)
    (left : outer.left = inner.body) (ea pa : List Annot)
    (right : outer.right = Interleave.literal ea pa (.loaded (.specified (.integer 0))))
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : Silmaril.Compile.Core.Verified.ConvInt.IsInt ready.literal)
    (runtime : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file ci = true) :
    let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
    ∃ m', LinkedStep file labels id addr .read value ⟨.effectExpr outer.body env,k,m⟩
      ⟨.value (specified (if value == ready.literal then 0 else 1)),
        .annotations [⟨none, [], false, addr, 4⟩] :: k,m'⟩ ∧
      Mem.Concrete.InitializedInt.Holds m' id addr value := by
  let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
  obtain ⟨l, zeroRuns⟩ := literalTask file labels ea pa
    (.loaded (.specified (.integer 0))) env m
  let mid := {m with currentLocation := l}
  obtain ⟨l', hinner⟩ := innerTask ready file labels base (initialized.location l) literalFits runtime
  let last := SeqReach.focusMemory inner.pureAnn
    {loadFocused ready.load {mid with currentLocation := l'} with lastUsed := some id}
  let n : Int := if value == ready.literal then 1 else 0
  let a : Access := ⟨none, [], false, addr, 4⟩
  rw [← left] at hinner
  rw [← right] at zeroRuns
  have idle : controlHasCCall (.effectExpr outer.left env) [] = false := by
    rw [left]
    have loadEq := parseLoad_eq ready.operand
    simp [PairStage.body, ← loadEq, ready.right_eq, Interleave.literal, controlHasCCall, hasCCall, loadTaskExpr]
  have arena := bindRoutedArena outer file labels (x := n) (y := 0) (xs := [a]) (k := k)
    zeroRuns hinner idle rfl (by simp [a])
  have hn : Silmaril.Compile.Core.Verified.ConvInt.IsInt n := by
    simp only [n]; split <;> (unfold Silmaril.Compile.Core.Verified.ConvInt.IsInt; decide)
  have hz : Silmaril.Compile.Core.Verified.ConvInt.IsInt 0 := by
    unfold Silmaril.Compile.Core.Verified.ConvInt.IsInt
    decide
  have computed := effectPureLocal file labels outer.pureAnn (m := last) (k := .annotations [a] :: k)
    (fun _ => evalTail outer env runtime hn hz)
  have equal : (if n == 0 then (1 : Int) else 0) = (if value == ready.literal then 0 else 1) := by
    simp only [n]; split <;> decide
  refine ⟨SeqReach.focusMemory outer.pureAnn last, arena.post (equal ▸ computed), ?_⟩
  have preserve {mem : Mem.Concrete.State} (h : Mem.Concrete.InitializedInt.Holds mem id addr value)
      (ann : List Annot) : Mem.Concrete.InitializedInt.Holds (SeqReach.focusMemory ann mem) id addr value := by
    rw [SeqReach.focusMemory_shape ann mem]
    exact h.location _
  have readMem := preserve (preserve ((initialized.location l).location l') ready.load.pureAnn) ready.load.loadAnn
  have held : Mem.Concrete.InitializedInt.Holds
      {loadFocused ready.load {mid with currentLocation := l'} with lastUsed := some id} id addr value :=
    ⟨readMem.aligned, ⟨readMem.live.alive, readMem.live.found⟩, readMem.bounded, readMem.bytes, readMem.plain⟩
  exact preserve (preserve held _) _

end Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard
