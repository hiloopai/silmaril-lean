module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
import Silmaril.Compiler.Core.Source.PureArena.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Pure
public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Cerberus.Core.SeqReach.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section
namespace Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard

open Silmaril.Cerberus Core Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
open Silmaril.Compile.Core.Verified.ConvInt
open Interleave MemoryTrace

/-- After the supplied operand tasks actually run in the arena, use the real
weak frame, retaining their access annotations and resulting memory. -/
theorem bindTracedArena {ci : Sym} (s : PairStage ci) (file : Program) (labels : Labels)
    {env : Env} {m m' : Mem.Concrete.State} {k : List Frame} {x y : Int} {xs ys : List Access} {names : List String}
    (runs : MemoryTrace.Tasks file labels false (.effectBind s.binding (.mk s.pureAnn (.pure s.tail)) env :: k)
      (Interleave.unseqTasks [s.left,s.right] env) m names [(0, specified x, xs),(1,specified y,ys)] m')
    (reads : ∀ a ∈ xs ++ ys, a.write = false) :
    MemoryTrace.Local file labels false ⟨.effectExpr s.body env, k, m⟩ names
      ⟨.effectExpr (.mk s.pureAnn (.pure s.tail)) (extendEnv [(s.lhs,specified x),(s.rhs,specified y)] env),
        .annotations (xs ++ ys) :: k, m'⟩ := by
  let finish : EE := .mk s.pureAnn (.pure s.tail)
  let stack := .effectBind s.binding finish env :: k
  have enter : requestAux file labels m (.effectExpr s.body env) k false =
      .next (.effectExpr (.mk s.arenaAnn (.unseq [s.left,s.right])) env) stack := by
    simp [PairStage.body, requestAux, awaitsScheduling, stack, finish]
  have hr := MemoryTrace.unseq file labels (ann := s.arenaAnn) runs (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) b hb
    · exact reads b (List.mem_append_left _ hb)
    · exact reads b (List.mem_append_right _ hb))
  have resume : requestAux file labels m' (.value (.tuple [specified x,specified y]))
      (.annotations (xs ++ ys) :: stack) false =
      .next (.effectExpr finish (extendEnv [(s.lhs,specified x),(s.rhs,specified y)] env))
        (.annotations (xs ++ ys) :: k) := by
    simp [requestAux, awaitsScheduling, stack, finish, s.matchPair]
  have plain (e : EE) (en : Env) : Interleave.Plain (.effectExpr e en) :=
    ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  refine .head (.next enter (plain _ _)) ?_
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hr
  exact hr.silentTail (.next resume (plain _ _))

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

theorem loadLocal (s : BodyRead.Load) (file : Program) (labels : Labels) (env : Env) (k : List Frame)
    {m : Mem.Concrete.State} {id addr value : Int}
    (global : env.lookup s.globalRef = some (.object (.pointer (.allocated id addr))))
    (key : s.pointer.key = s.binder.key) (initialized : Mem.Concrete.InitializedInt.Holds m id addr value) :
    Local file labels false ⟨.effectExpr (loadTaskExpr s) env, k, m⟩ ["Load"]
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
  refine .head (.next (k' := k) (by simp [requestAux, awaitsScheduling])
    (plainApply (.memory .load) [ty,v])) ?_
  refine .single (.memory (name := "Load") ?_)
  simp [requestAux, awaitsScheduling, memoryRequest, ty, v, tags, rd, ac, fromMemory, specified, ending]
  rfl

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
    ∃ l, Local file labels false ⟨.effectExpr s.body env, k, m⟩ ["Load"]
      ⟨.effectExpr (.mk s.pureAnn (.pure s.tail))
        (extendEnv [(s.lhs,specified value),(s.rhs,specified cmp)] env),
        .annotations [⟨none, [], false, addr, 4⟩] :: k,
        {loadFocused load {m with currentLocation := l} with lastUsed := some id}⟩ := by
  have source := parseLoad_eq operand
  have idle : controlHasCCall (.effectExpr (loadTaskExpr load) env) [] = false := by
    simp [controlHasCCall, loadTaskExpr, hasCCall]
  obtain ⟨l, literalRuns⟩ := literalTask file labels ea pa
    (.loaded (.specified (.integer cmp))) env m
  let finish : EE := .mk s.pureAnn (.pure s.tail)
  let stack := Frame.effectBind s.binding finish env :: k
  let focus := {m with currentLocation := l}
  have loadRuns := loadTask load file labels env global key (initialized.location l)
  have runs : Tasks file labels false stack
      (unseqTasks [loadTaskExpr load, Interleave.literal ea pa (.loaded (.specified (.integer cmp)))] env)
      m ["Load"] [(0, specified value, [⟨none, [], false, addr, 4⟩]), (1, specified cmp, [])]
      {loadFocused load focus with lastUsed := some id} := by
    change Tasks file labels false stack
      ([(0, .effectExpr (loadTaskExpr load) env, [])] ++ [(1, _, []) ]) m ([] ++ ["Load"])
      ([(0, specified value, [⟨none, [], false, addr, 4⟩])] ++ [(1, specified cmp, [])]) _
    refine .snoc (first := focus) (a := []) ?_ (.snoc (ts := []) (a := ["Load"]) (b := [])
      (first := {loadFocused load focus with lastUsed := some id}) ?_ .nil)
    · simpa [taskFlag, idle, literal, runtimeValue, runtimeLoaded, runtimeObject, specified, focus] using literalRuns
    · simpa [taskFlag] using loadRuns
  rw [source, ← rhs] at runs
  exact ⟨l, bindTracedArena s file labels runs (by simp)⟩

/-- Inner arena plus the real pure continuation: a complete task for the
outer comparison. Diagnostic and read-access data are carried through. -/
theorem innerTask {ci global : Sym} {s : PairStage ci} (ready : SelectedLoad s global)
    (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr value : Int}
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : Silmaril.Compile.Core.Verified.ConvInt.IsInt ready.literal)
    (runtime : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file ci = true) :
    let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
    ∃ l, Task file labels false ⟨.effectExpr s.body env, [], m⟩ ["Load"]
      (specified (if value == ready.literal then 1 else 0)) [⟨none, [], false, addr, 4⟩]
      (SeqReach.focusMemory s.pureAnn {loadFocused ready.load {m with currentLocation := l} with lastUsed := some id}) := by
  let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
  have found : env.lookup ready.load.globalRef = some (.object (.pointer (.allocated id addr))) :=
    Silmaril.Compile.Core.Verified.ConvInt.lookup_one ready.globalKey
  obtain ⟨l, arena⟩ := tracedInnerArena s ready.load file labels env (k := []) ready.operand ready.effectAnn ready.pureAnn
    ready.right_eq found ready.pointerKey initialized
  exact ⟨l, [.annotations [⟨none, [], false, addr, 4⟩]], arena.thenSilent
    (effectPureLocal file labels s.pureAnn (fun _ => evalTail s env runtime initialized.bounded literalFits)), rfl⟩

theorem outerToBit {ci global : Sym} {inner : PairStage ci} (ready : SelectedLoad inner global)
    (outer : PairStage ci) (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr value : Int} (k : List Frame)
    (left : outer.left = inner.body) (ea pa : List Annot)
    (right : outer.right = Interleave.literal ea pa (.loaded (.specified (.integer 0))))
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : Silmaril.Compile.Core.Verified.ConvInt.IsInt ready.literal)
    (runtime : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file ci = true) :
    let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
    ∃ m', Local file labels false ⟨.effectExpr outer.body env,k,m⟩ ["Load"]
      ⟨.value (specified (if value == ready.literal then 0 else 1)),
        .annotations [⟨none, [], false, addr, 4⟩] :: k,m'⟩ ∧
      Mem.Concrete.InitializedInt.Holds m' id addr value := by
  let env := extendEnv [(global, .object (.pointer (.allocated id addr)))] base
  have loadEq := parseLoad_eq ready.operand
  have idle : controlHasCCall (.effectExpr inner.body env) [] = false := by
    simp [PairStage.body, ← loadEq, ready.right_eq, Interleave.literal, controlHasCCall, hasCCall, loadTaskExpr]
  obtain ⟨l, zeroRuns⟩ := literalTask file labels ea pa
    (.loaded (.specified (.integer 0))) env m
  let mid := {m with currentLocation := l}
  obtain ⟨l', hinner⟩ := innerTask ready file labels base (initialized.location l) literalFits runtime
  let finish : EE := .mk outer.pureAnn (.pure outer.tail)
  let stack := Frame.effectBind outer.binding finish env :: k
  let last := SeqReach.focusMemory inner.pureAnn
    {loadFocused ready.load {mid with currentLocation := l'} with lastUsed := some id}
  let n : Int := if value == ready.literal then 1 else 0
  let a : Access := ⟨none, [], false, addr, 4⟩
  have runs : Tasks file labels false stack (unseqTasks [outer.left,outer.right] env)
      m ["Load"] [(0,specified n,[a]),(1,specified 0,[])] last := by
    rw [left, right]
    change Tasks file labels false stack
      ([(0, .effectExpr inner.body env, [])] ++ [(1, _, []) ]) m ([] ++ ["Load"])
      ([(0, specified n, [a])] ++ [(1, specified 0, [])]) last
    refine .snoc (first := mid) (a := []) ?_ (.snoc (ts := []) (first := last) (a := ["Load"]) (b := []) ?_ .nil)
    · simpa [taskFlag, idle, Interleave.literal, runtimeValue, runtimeLoaded, runtimeObject, specified, mid] using zeroRuns
    · simpa [taskFlag, env, n, a, last, mid] using hinner
  have arena := bindTracedArena outer file labels runs (by simp [a])
  have hn : Silmaril.Compile.Core.Verified.ConvInt.IsInt n := by
    simp only [n]; split <;> (unfold Silmaril.Compile.Core.Verified.ConvInt.IsInt; decide)
  have hz : Silmaril.Compile.Core.Verified.ConvInt.IsInt 0 := by
    unfold Silmaril.Compile.Core.Verified.ConvInt.IsInt
    decide
  have computed := effectPureLocal file labels outer.pureAnn (m := last) (k := .annotations [a] :: k)
    (fun _ => evalTail outer env runtime hn hz)
  have equal : (if n == 0 then (1 : Int) else 0) = (if value == ready.literal then 0 else 1) := by
    simp only [n]; split <;> decide
  refine ⟨SeqReach.focusMemory outer.pureAnn last, arena.thenSilent (equal ▸ computed), ?_⟩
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
