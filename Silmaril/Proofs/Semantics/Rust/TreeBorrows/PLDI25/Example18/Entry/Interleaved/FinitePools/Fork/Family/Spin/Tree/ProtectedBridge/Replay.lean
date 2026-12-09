module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open PhaseScheduler (Model Slot runtimePool)
open Example18.OpenCall (callExpr seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

private theorem closed_code {m : Model} {calls : Bool} (r : Source.Result) :
    CallerCode m calls r.toExpr := by
  cases r <;> trivial

private theorem result_subst (r value : Source.Result) (name : String) :
    r.toExpr.subst name value = r.toExpr := by
  cases r <;> simp only [Result.toExpr, Expr.subst]

private theorem result_ready (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

private theorem call_free_subst {m : Model} (e : Source.Expr) (name : String) (value : Source.Result) :
    CallerCode m false (e.subst name value) ↔ CallerCode m false e := by
  cases e <;> simp only [Expr.subst, CallerCode, Bool.false_eq_true, false_and]
  case var x =>
    split <;> first | exact iff_of_true (closed_code value) trivial | rfl
  case endCall e | deref e _ | copy e | free e => exact call_free_subst e name value
  case write a b | retag a b _ _ _ _ =>
    exact and_congr (call_free_subst a name value) (call_free_subst b name value)
  case letE binder rhs body =>
    split
    · exact and_congr (call_free_subst rhs name value) Iff.rfl
    · exact and_congr (call_free_subst rhs name value) (call_free_subst body name value)
  all_goals rfl
termination_by structural e

private theorem enable_calls {m : Model} (e : Source.Expr)
    (h : CallerCode m false e) : CallerCode m true e := by
  cases e <;> simp only [CallerCode, Bool.false_eq_true, false_and] at h ⊢
  case endCall e | deref e _ | copy e | free e => exact enable_calls e h
  case write a b | retag a b _ _ _ _ | letE _ a b =>
    exact ⟨enable_calls a h.1, enable_calls b h.2⟩
  all_goals first | exact h.elim | trivial
termination_by structural e

private theorem code_subst {m : Model} (e : Source.Expr) (h : CallerCode m true e)
    (name : String) (value : Source.Result) : CallerCode m true (e.subst name value) := by
  cases e <;> simp only [Expr.subst, CallerCode, true_and] at h ⊢
  case var x => split <;> first | exact closed_code value | trivial
  case call fn arg =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, code⟩
    · exact .inl ⟨by simp only [Expr.subst], result_subst ..⟩
    · exact .inr (.inl ⟨by simp only [Expr.subst], result_subst ..⟩)
    · exact .inr (.inr ⟨by simp only [Expr.subst], code_subst arg code name value⟩)
  case endCall e | deref e _ | copy e | free e => exact code_subst e h name value
  case write a b | retag a b _ _ _ _ =>
    exact ⟨code_subst a h.1 name value, code_subst b h.2 name value⟩
  case letE binder rhs body =>
    split
    · exact ⟨code_subst rhs h.1 name value, h.2⟩
    · exact ⟨code_subst rhs h.1 name value, code_subst body h.2 name value⟩
  all_goals exact h
termination_by structural e

private theorem code_bind {m : Model} {binder : Option String} {body : Source.Expr}
    (h : CallerCode m true body) (value : Source.Result) :
    CallerCode m true (body.bindResult binder value) := by
  cases binder with
  | none => exact h
  | some name => exact code_subst body h name value

private theorem frame_code {m : Model} (frame : Source.Frame) {a b : Source.Expr}
    (running : a.toResult = none) (h : CallerCode m true (frame.fill a)) :
    CallerCode m true a ∧ (CallerCode m true b → CallerCode m true (frame.fill b)) := by
  cases frame <;> simp only [Source.Frame.fill, CallerCode, true_and] at h ⊢
  case callL =>
    rcases h with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at running <;> cases running
  case callR =>
    rcases h with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨eq, ha⟩
    · rw [eq, result_ready] at running; cases running
    · rw [eq, result_ready] at running; cases running
    · exact ⟨ha, fun hb => .inr (.inr ⟨eq, hb⟩)⟩
  all_goals first
    | exact h.elim
    | exact ⟨h.1, fun hb => ⟨hb, h.2⟩⟩
    | exact ⟨h.2, fun hb => ⟨h.1, hb⟩⟩
    | exact ⟨h, id⟩

private theorem fill_code {m : Model} (frames : List Source.Frame) {a b : Source.Expr}
    (running : a.toResult = none) (h : CallerCode m true (Source.fill frames a)) :
    CallerCode m true a ∧ (CallerCode m true b → CallerCode m true (Source.fill frames b)) := by
  induction frames generalizing a b with
  | nil => exact ⟨h, id⟩
  | cons frame frames ih =>
    have under : (frame.fill a).toResult = none := by cases frame <;> rfl
    obtain ⟨inside, outer⟩ := ih (b := frame.fill b) under h
    obtain ⟨code, restore⟩ := frame_code frame running inside
    exact ⟨code, fun next => outer (restore next)⟩

private theorem body_code {m : Model} {reads writes : Sparse.Place → Prop} {rel : OpenCall.ScalarRel}
    {depth : Bool} {t s : Source.Expr} (body : Callee.Read.BodyAt reads writes rel depth t s) :
    CallerCode m true s := by
  induction body with
  | ret | last | bind => trivial
  | read _ _ ih | discard _ _ ih | stored _ ih => exact ⟨trivial, ih⟩
  | store _ _ _ ih => exact ⟨⟨trivial, trivial⟩, ih⟩
  | invoke => exact ⟨⟨rfl, .inr (.inr ⟨rfl, trivial⟩)⟩, trivial⟩
  | child _ ih => exact ⟨ih, trivial⟩

private theorem protected_entry_code (m : Model) : CallerCode m true entry := by
  simp [entry, callAndClose, seq, CallerCode]

private theorem dispatch_code {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) {name : String} {fn : OpenCall.Function}
    {arg : Source.Result} (lookup : m.sourceProgram name = some fn)
    (code : CallerCode m true (callExpr name arg)) : CallerCode m true (fn.apply arg) := by
  rcases code.2 with ⟨nameEq, argEq⟩ | ⟨nameEq, argEq⟩ | ⟨nameEq, _⟩
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    have args := congrArg Expr.toResult argEq
    rw [result_ready, result_ready] at args
    subst name
    cases Option.some.inj args
    obtain ⟨_, _, _, installed, _, applied⟩ := programs.f
    rw [installed] at lookup
    cases lookup
    rw [applied]
    exact protected_entry_code _
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    have args := congrArg Expr.toResult argEq
    rw [result_ready, result_ready] at args
    subst name
    cases Option.some.inj args
    rcases programs.g with certified | ⟨_, _, _, installed, _, applied⟩
    · obtain ⟨_, _, bodies⟩ := certified.related fn lookup
      exact body_code (bodies m.argGT m.argGS)
    · rw [installed] at lookup
      cases lookup
      rw [applied]
      trivial
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    subst name
    obtain ⟨_, h, mode, _, installed, applied⟩ := programs.h
    rw [installed] at lookup
    have same : fn = h := Option.some.inj lookup.symm
    subst fn
    have sample : CallerCode m false (h.apply (.val [.callId 0])) := by
      rw [(applied 0).2]
      cases mode <;> trivial
    have template := (call_free_subst (m := m) h.body h.parameter (.val [.callId 0])).mp sample
    exact enable_calls _ ((call_free_subst h.body h.parameter arg).mpr template)

private theorem copy_info {m : Model} {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (rule : Source.CopyBindHead a s b s' spawned) :
    a.toResult = none ∧ spawned = [] ∧ (CallerCode m true a → CallerCode m true b) := by
  cases rule with
  | bind => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
  | copyPositive | copyZero => exact ⟨rfl, rfl, fun _ => trivial⟩

private theorem scheduled_head_info {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (rule : Scheduled.Head m.sourceProgram a s b s' spawned) :
    a.toResult = none ∧ spawned = [] ∧ (CallerCode m true a → CallerCode m true b) := by
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => exact ⟨rfl, rfl, fun _ => trivial⟩
    | entry rule =>
      cases rule with
      | initCallIS | retagIS => exact ⟨rfl, rfl, fun _ => trivial⟩
      | copyBind rule => exact copy_info rule
      | openCall rule =>
        cases rule with
        | pure step =>
          cases step with
          | callPS found => exact ⟨rfl, rfl, dispatch_code programs found⟩
          | letPS => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
          | refPS => exact ⟨rfl, rfl, False.elim⟩
          | casePS => exact ⟨rfl, rfl, False.elim⟩
        | write => exact ⟨rfl, rfl, fun _ => trivial⟩
  · cases rule with
    | letPS => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
    | headImpure rule _ => cases rule <;> exact ⟨rfl, rfl, fun _ => trivial⟩
  · cases rule with
    | letPS => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
    | headImpure rule _ => cases rule; exact ⟨rfl, rfl, fun _ => trivial⟩
  · cases rule with
    | copyBind rule => exact copy_info rule
    | derefPS => exact ⟨rfl, rfl, fun _ => trivial⟩

private theorem code_of_thread {m : Model} {a b : Source.Expr} (h : CallerCode m true a)
    (found : asThread a = .inl b) : CallerCode m true b := by
  cases result : a.toResult with
  | none =>
    simp only [asThread, result, Sum.inl.injEq] at found
    exact found ▸ h
  | some r => simp [asThread, result] at found

private theorem primitive_code {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (code : CallerCode m true a)
    (actual : Source.PrimStep (Fork.Head m.sourceProgram) a s b s' spawned) :
    spawned = [] ∧ CallerCode m true b := by
  obtain ⟨frames, redex, reduct, rfl, rfl, head⟩ := actual
  cases head with
  | fork =>
    have no : CallerCode m true (.fork _) := (fill_code (b := .val [.poison]) frames rfl code).1
    exact no.elim
  | scheduled step =>
    obtain ⟨running, empty, preserves⟩ := scheduled_head_info programs step
    obtain ⟨before, restore⟩ := fill_code (b := reduct) frames running code
    exact ⟨empty, restore (preserves before)⟩

theorem source_step_code {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {s s' : Pool} {i : Nat} {e : Source.Expr} {spawned : List Source.Expr}
    (programs : Programs m borrow reads) (found : s.threads[i]? = some (.inl e))
    (code : CallerCode m true e) (step : Fork.Step m.sourceProgram s i spawned s') :
    spawned = [] ∧ ∀ {out}, s'.threads[i]? = some (.inl out) → CallerCode m true out := by
  cases step with
  | run lookup actual =>
    cases Option.some.inj (found.symm.trans lookup)
    obtain ⟨rfl, after⟩ := primitive_code programs code actual
    refine ⟨rfl, ?_⟩
    intro out running
    change (s.threads.set i _ ++ [])[i]? = some (.inl out) at running
    rw [List.append_nil, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at running
    exact code_of_thread after (Option.some.inj running)

private theorem replay_code {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {s s' : Pool} {schedule : List Nat}
    (programs : Programs m borrow reads)
    (code : ∀ {e}, s.threads[0]? = some (.inl e) → CallerCode m true e)
    (run : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) s schedule s') :
    ∀ {e}, s'.threads[0]? = some (.inl e) → CallerCode m true e := by
  induction run with
  | refl => exact code
  | @cons p next last i schedule step tail ih =>
    apply ih
    intro e found
    by_cases selected : i = 0
    · subst i
      obtain ⟨_, lookup⟩ := Finite.selected_lookup (Fork.empty_step_iff.mpr step)
      exact (source_step_code programs lookup (code lookup) (Fork.empty_step_iff.mpr step)).2 found
    · cases step with
      | run atSlot actual =>
        exact code ((List.getElem?_set_ne selected).symm.trans found)

theorem replay_no_fork {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {s : Slot}
    (programs : Programs m borrow reads) (code : ∀ {e}, s.1 = .inl e → CallerCode m true e) :
    ReplayNoFork m.sourceProgram s := by
  intro _ last run e spawned next running step
  have initial : ∀ {out}, (runtimePool s).threads[0]? = some (.inl out) → CallerCode m true out :=
    fun h => code (Option.some.inj h)
  exact (source_step_code programs (s := runtimePool (.inl e, last.state)) rfl
    (replay_code programs initial run running) step).1

theorem literal_source_code (m : Model) (old : Sparse.NumericTag) :
    CallerCode m true (Allocation.entryExpr (.pointer m.loc old) m.argFS m.argGS false) := by
  simp [Allocation.entryExpr, Allocation.callBody, Allocation.newPlace, Allocation.localBody,
    Allocation.retagPlace, Allocation.callsWith, OpenCall.callExpr, OpenCall.seq, CallerCode]

private theorem call_g_code (m : Model) : CallerCode m true (callExpr "g" m.argGS) :=
  ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩

private theorem rest_g_code (m : Model) : CallerCode m true m.restGS := by
  simp [PhaseScheduler.Model.restGS, OpenCall.afterG, seq,
    Example18.exit, CallerCode]

private theorem at_g_code (m : Model) : CallerCode m true m.atGS :=
  ⟨call_g_code m, rest_g_code m⟩

private theorem rest_f_code (m : Model) : CallerCode m true m.restFS :=
  ⟨⟨trivial, trivial⟩, at_g_code m⟩

private theorem before_retag_code {m : Model} {borrow : Reborrow} {child : CallId} {e : Source.Expr}
    (stage : BeforeRetag borrow child e) : CallerCode m true e := by
  cases stage with
  | bindId =>
    exact (protected_entry_code m)
  | dispatch =>
    exact ⟨⟨rfl, .inr (.inr ⟨rfl, trivial⟩)⟩, ⟨trivial, trivial⟩⟩
  | retagging mode => cases mode <;> trivial

private theorem after_retag_code {m : Model} {borrow : Reborrow} {child : CallId}
    {via : Sparse.NumericTag} {t s : Source.Expr} (stage : AfterRetag m borrow child via t s) :
    CallerCode m true s := by
  cases stage <;> trivial

private theorem local_code {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Local m borrow reads t s) {e : Source.Expr} (running : s.1 = .inl e) :
    CallerCode m true e := by
  cases phase with
  | dispatch =>
    cases running
    exact ⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, rest_f_code m⟩
  | opening =>
    cases running
    exact ⟨protected_entry_code m, rest_f_code m⟩
  | empty stage _ =>
    cases running
    exact ⟨before_retag_code stage, rest_f_code m⟩
  | live stage _ =>
    cases running
    exact ⟨after_retag_code stage, rest_f_code m⟩
  | resuming =>
    cases running
    exact ⟨⟨trivial, trivial⟩, rest_f_code m⟩
  | resultValue =>
    cases running
    exact ⟨trivial, rest_f_code m⟩

private theorem tail_code {m : Model} {reads : Sparse.Place → Prop} {t s : Slot}
    (phase : Readers.Loop.Scoped.Tail m reads reads t s) {e : Source.Expr} (running : s.1 = .inl e) :
    CallerCode m true e := by
  cases phase with
  | f impossible => exact impossible.elim
  | copy =>
    cases running
    exact rest_f_code m
  | deref | write =>
    cases running
    exact ⟨⟨trivial, trivial⟩, at_g_code m⟩
  | discard =>
    cases running
    exact ⟨trivial, at_g_code m⟩
  | g pending _ =>
    cases running
    refine ⟨?_, rest_g_code m⟩
    cases pending with
    | certified _ body =>
      cases body with
      | dispatch => exact call_g_code m
      | body h => exact body_code h
    | emptyCall => exact call_g_code m
    | emptyResult => trivial
  | cleanup phase =>
    cases phase with
    | cleanup => exact code_of_thread (rest_g_code m) running
    | published | exit | ended => cases running; trivial
    | returned => cases running

theorem phase_replay_no_fork {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (programs : Programs m borrow reads) (phase : Phase m borrow reads t s) :
    ReplayNoFork m.sourceProgram s := by
  apply replay_no_fork programs
  intro e running
  rcases phase with localPhase | tail
  · exact local_code localPhase running
  · exact tail_code tail running

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
