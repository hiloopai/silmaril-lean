module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (Prefix)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested (HelperBodies)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (TailAt)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (ReplayNoFork)
open PhaseScheduler (Model Slot runtimePool)
open OpenCall (callExpr seq)

/-- Replay admits the literal outer calls, protected-scope helpers and
ordinary helper names from the supplied policy. Scope-helper arguments
may contain their local binder. Ordinary helper arguments are concrete
scalars. -/
@[expose] def Code (m : Model) (plan : List ScopeSite) (extra : String → Prop) (calls : Bool) : Source.Expr → Prop
  | .val _ | .place _ | .var _ | .initCall | .alloc _ => True
  | .copy e | .deref e _ | .free e | .endCall e => Code m plan extra calls e
  | .write a b | .retag a b _ _ _ _ | .letE _ a b => Code m plan extra calls a ∧ Code m plan extra calls b
  | .caseE guard [zero, one] => Code m plan extra calls guard ∧
      Code m plan extra calls zero ∧ Code m plan extra calls one
  | .call fn arg => calls = true ∧
      ((fn = .val [.function "f"] ∧ arg = m.argFS.toExpr) ∨
       (fn = .val [.function "g"] ∧ arg = m.argGS.toExpr) ∨
       ((∃ node ∈ plan, fn = .val [.function node.helper]) ∧ Code m plan extra calls arg) ∨
       (∃ name, extra name ∧ fn = .val [.function name] ∧ ∃ v : Sparse.Scalar, arg = .val [v]))
  | _ => False

private theorem closed_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {calls : Bool} (r : Source.Result) :
    Code m plan extra calls r.toExpr := by
  cases r <;> trivial

private theorem result_subst (r value : Source.Result) (name : String) :
    r.toExpr.subst name value = r.toExpr := by
  cases r <;> simp only [Result.toExpr, Expr.subst]

private theorem result_ready (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

/-- Substituting a result for a variable preserves and reflects call-free syntax. -/
private theorem call_free_subst {m : Model} {plan : List ScopeSite} {extra : String → Prop} (e : Source.Expr) (name : String) (value : Source.Result) :
    Code m plan extra false (e.subst name value) ↔ Code m plan extra false e := by
  cases e <;> simp only [Expr.subst, Code, Bool.false_eq_true, false_and]
  case var x =>
    split <;> first | exact iff_of_true (closed_code value) trivial | rfl
  case caseE guard arms =>
    rcases arms with _ | ⟨zero, _ | ⟨one, _ | ⟨_, _⟩⟩⟩
    all_goals simp only [List.map_nil, List.map_cons, Code]
    all_goals first
      | exact and_congr (call_free_subst guard name value)
          (and_congr (call_free_subst zero name value) (call_free_subst one name value))
      | rfl
  case endCall e | deref e _ | copy e | free e => exact call_free_subst e name value
  case write a b | retag a b _ _ _ _ =>
    exact and_congr (call_free_subst a name value) (call_free_subst b name value)
  case letE binder rhs body =>
    split
    · exact and_congr (call_free_subst rhs name value) Iff.rfl
    · exact and_congr (call_free_subst rhs name value) (call_free_subst body name value)
  all_goals rfl
termination_by structural e

theorem enable_calls {m : Model} {plan : List ScopeSite} {extra : String → Prop} (e : Source.Expr)
    (h : Code m plan extra false e) : Code m plan extra true e := by
  cases e <;> simp (config := { failIfUnchanged := false }) only [Code, Bool.false_eq_true, false_and] at h ⊢
  case caseE guard arms =>
    rcases arms with _ | ⟨zero, _ | ⟨one, _ | ⟨_, _⟩⟩⟩
    all_goals first
      | exact ⟨enable_calls guard h.1, enable_calls zero h.2.1, enable_calls one h.2.2⟩
      | exact h.elim
  case endCall e | deref e _ | copy e | free e => exact enable_calls e h
  case write a b | retag a b _ _ _ _ | letE _ a b =>
    exact ⟨enable_calls a h.1, enable_calls b h.2⟩
  all_goals first | exact h.elim | trivial
termination_by structural e

private theorem code_subst {m : Model} {plan : List ScopeSite} {extra : String → Prop} (e : Source.Expr) (h : Code m plan extra true e)
    (name : String) (value : Source.Result) : Code m plan extra true (e.subst name value) := by
  cases e <;> simp only [Expr.subst, Code, true_and] at h ⊢
  case var x => split <;> first | exact closed_code value | trivial
  case call fn arg =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨node, member, rfl⟩, code⟩ | ⟨name, admitted, rfl, v, rfl⟩
    · exact .inl ⟨by simp only [Expr.subst], result_subst ..⟩
    · exact .inr (.inl ⟨by simp only [Expr.subst], result_subst ..⟩)
    · exact .inr (.inr (.inl ⟨⟨node, member, by simp only [Expr.subst]⟩, code_subst arg code name value⟩))
    · exact .inr (.inr (.inr ⟨name, admitted, by simp only [Expr.subst], v, by simp only [Expr.subst]⟩))
  case caseE guard arms =>
    rcases arms with _ | ⟨zero, _ | ⟨one, _ | ⟨_, _⟩⟩⟩
    all_goals simp only [List.map_nil, List.map_cons, Code]
    all_goals first
      | exact ⟨code_subst guard h.1 name value, code_subst zero h.2.1 name value,
          code_subst one h.2.2 name value⟩
      | exact h.elim
  case endCall e | deref e _ | copy e | free e => exact code_subst e h name value
  case write a b | retag a b _ _ _ _ =>
    exact ⟨code_subst a h.1 name value, code_subst b h.2 name value⟩
  case letE binder rhs body =>
    split
    · exact ⟨code_subst rhs h.1 name value, h.2⟩
    · exact ⟨code_subst rhs h.1 name value, code_subst body h.2 name value⟩
  all_goals exact h
termination_by structural e

private theorem code_bind {m : Model} {plan : List ScopeSite} {extra : String → Prop} {binder : Option String} {body : Source.Expr}
    (h : Code m plan extra true body) (value : Source.Result) :
    Code m plan extra true (body.bindResult binder value) := by
  cases binder with
  | none => exact h
  | some name => exact code_subst body h name value

private theorem frame_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} (frame : Source.Frame) {a b : Source.Expr}
    (running : a.toResult = none) (h : Code m plan extra true (frame.fill a)) :
    Code m plan extra true a ∧ (Code m plan extra true b → Code m plan extra true (frame.fill b)) := by
  cases frame <;> simp only [Source.Frame.fill, Code, true_and] at h ⊢
  case callL =>
    rcases h with ⟨eq, _⟩ | ⟨eq, _⟩ | ⟨⟨_, _, eq⟩, _⟩ | ⟨_, _, eq, _⟩ <;> rw [eq] at running <;> cases running
  case callR =>
    rcases h with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨eq, ha⟩ | ⟨_, _, _, _, eq⟩
    · rw [eq, result_ready] at running; cases running
    · rw [eq, result_ready] at running; cases running
    · exact ⟨ha, fun hb => .inr (.inr (.inl ⟨eq, hb⟩))⟩
    · rw [eq] at running; cases running
  case caseScrutinee arms =>
    rcases arms with _ | ⟨zero, _ | ⟨one, _ | ⟨_, _⟩⟩⟩
    all_goals first | exact ⟨h.1, fun after => ⟨after, h.2⟩⟩ | exact h.elim
  all_goals first
    | exact h.elim
    | exact ⟨h.1, fun hb => ⟨hb, h.2⟩⟩
    | exact ⟨h.2, fun hb => ⟨h.1, hb⟩⟩
    | exact ⟨h, id⟩

private theorem fill_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} (frames : List Source.Frame) {a b : Source.Expr}
    (running : a.toResult = none) (h : Code m plan extra true (Source.fill frames a)) :
    Code m plan extra true a ∧ (Code m plan extra true b → Code m plan extra true (Source.fill frames b)) := by
  induction frames generalizing a b with
  | nil => exact ⟨h, id⟩
  | cons frame frames ih =>
    have under : (frame.fill a).toResult = none := by cases frame <;> rfl
    obtain ⟨inside, outer⟩ := ih (b := frame.fill b) under h
    obtain ⟨code, restore⟩ := frame_code frame running inside
    exact ⟨code, fun next => outer (restore next)⟩

theorem flat_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {reads writes : Sparse.Place → Prop}
    {rel : OpenCall.ScalarRel} {t s : Source.Expr}
    (body : Callee.Read.BodyAt reads writes rel false t s) : Code m plan extra false s := by
  generalize depthEq : false = level at body
  induction body with
  | ret | last | bind => trivial
  | read _ _ ih | discard _ _ ih | stored _ ih => exact ⟨trivial, ih depthEq⟩
  | store _ _ _ ih => exact ⟨⟨trivial, trivial⟩, ih depthEq⟩
  | invoke | child => cases depthEq

private theorem callee_code {m : Model} {plan : List ScopeSite} {depth : Bool} {extra : String → Prop} {reads writes : Sparse.Place → Prop}
    {rel : OpenCall.ScalarRel} {t s : Source.Expr}
    (admit : depth = true → extra "h") (body : Callee.Read.BodyAt reads writes rel depth t s) : Code m plan extra true s := by
  induction body with
  | ret | last | bind => trivial
  | read _ _ ih | discard _ _ ih | stored _ ih => exact ⟨trivial, ih admit⟩
  | store _ _ _ ih => exact ⟨⟨trivial, trivial⟩, ih admit⟩
  | invoke => exact ⟨⟨rfl, .inr (.inr (.inr ⟨"h", admit rfl, rfl, _, rfl⟩))⟩, trivial⟩
  | child body _ => exact ⟨enable_calls _ (flat_code body), trivial⟩

private theorem helper_call_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {node : ScopeSite}
    {id : Source.Expr} (member : node ∈ plan) (argument : Code m plan extra true id) :
    Code m plan extra true (.call (.val [.function node.helper]) id) :=
  ⟨rfl, .inr (.inr (.inl ⟨⟨node, member, rfl⟩, argument⟩))⟩

private theorem with_id_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {node : ScopeSite}
    {id inside : Source.Expr} (member : node ∈ plan) (arg : Code m plan extra true id)
    (code : Code m plan extra true inside) : Code m plan extra true (withId node inside id) :=
  ⟨helper_call_code member arg, code, arg, trivial⟩

private theorem body_code {m : Model} {plan todo : List ScopeSite} {extra : String → Prop}
    (admitted : ∀ node ∈ todo, node ∈ plan) : Code m plan extra true (body todo) := by
  induction todo with
  | nil => trivial
  | cons node todo ih =>
    exact ⟨trivial, with_id_code (admitted node (by simp)) trivial
      (ih (fun site member => admitted site (List.mem_cons_of_mem node member)))⟩

/-- Source-only replay uses the actual dispatch table independently of heap access.
The graph and one-helper certificates each supply these syntax facts. -/
structure ReplayBodies (m : Model) (plan : List ScopeSite) (extra : String → Prop) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS plan
  helpers : ∀ node ∈ plan, HelperBodies m.targetProgram m.sourceProgram node.helper node.borrow
  g : ∀ {fn}, m.sourceProgram "g" = some fn → Code m plan extra true (fn.apply m.argGS)
  ordinary : ∀ {name fn v}, extra name → m.sourceProgram name = some fn →
    Code m plan extra true (fn.apply (.val [v]))

private theorem dispatch_code {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    (programs : ReplayBodies m plan extra) {name : String} {fn : OpenCall.Function}
    {arg : Source.Result} (lookup : m.sourceProgram name = some fn)
    (code : Code m plan extra true (callExpr name arg)) : Code m plan extra true (fn.apply arg) := by
  rcases code.2 with ⟨nameEq, argEq⟩ | ⟨nameEq, argEq⟩ | ⟨⟨node, member, nameEq⟩, _⟩ | ⟨helper, admitted, nameEq, v, argEq⟩
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    have args := congrArg Expr.toResult argEq
    rw [result_ready, result_ready] at args
    subst name
    cases Option.some.inj args
    obtain ⟨_, _, _, installed, _, applied⟩ := programs.f
    rw [installed] at lookup
    cases lookup
    rw [applied]
    exact body_code (fun _ h => h)
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    have args := congrArg Expr.toResult argEq
    rw [result_ready, result_ready] at args
    subst name
    cases Option.some.inj args
    exact programs.g lookup
  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    subst name
    obtain ⟨_, helper, _, installed, applied⟩ := programs.helpers node member
    rw [installed] at lookup
    have same : fn = helper := Option.some.inj lookup.symm
    subst fn
    have sample : Code m plan extra false (helper.apply (.val [.callId 0])) := by
      rw [(applied 0).2]
      trivial
    have template := (call_free_subst (m := m) (plan := plan) (extra := extra) helper.body helper.parameter (.val [.callId 0])).mp sample
    exact enable_calls _ ((call_free_subst helper.body helper.parameter arg).mpr template)

  · simp only [Expr.val.injEq, List.cons.injEq, Sparse.Scalar.function.injEq, and_true] at nameEq
    subst name
    have args := congrArg Expr.toResult argEq
    change arg.toExpr.toResult = some (.val [v]) at args
    rw [result_ready] at args
    cases Option.some.inj args
    exact programs.ordinary admitted lookup

private theorem replay_bodies {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    (programs : ProgramsAt m plan reads depth) : ReplayBodies m plan (fun name => depth = true ∧ name = "h") where
  f := programs.f
  helpers := programs.helpers
  g lookup := by
    rcases programs.g with certified | ⟨_, _, _, installed, _, applied⟩
    · obtain ⟨_, _, bodies⟩ := certified.related _ lookup
      exact callee_code (fun h => ⟨h, rfl⟩) (bodies m.argGT m.argGS)
    · rw [installed] at lookup
      cases lookup
      rw [applied]
      trivial
  ordinary {name fn v} admitted lookup := by
    obtain ⟨atDepth, rfl⟩ := admitted
    obtain ⟨_, _, bodies⟩ := (programs.childG atDepth).related fn lookup
    have sample : Code m plan (fun name => depth = true ∧ name = "h") false (fn.apply (.val [.integer 0])) :=
      flat_code (bodies programs.zero)
    have template := (call_free_subst fn.body fn.parameter (.val [.integer 0])).mp sample
    exact enable_calls _ ((call_free_subst fn.body fn.parameter (.val [v])).mpr template)

private theorem copy_info {m : Model} {plan : List ScopeSite} {extra : String → Prop} {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (rule : Source.CopyBindHead a s b s' spawned) :
    a.toResult = none ∧ spawned = [] ∧ (Code m plan extra true a → Code m plan extra true b) := by
  cases rule with
  | bind => exact ⟨rfl, rfl, fun code => code_bind code.2 _⟩
  | copyPositive | copyZero => exact ⟨rfl, rfl, fun _ => trivial⟩

private theorem selected_code {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    {guard out : Source.Expr} {arms : List Source.Expr}
    (code : Code m plan extra true (.caseE guard arms)) (member : out ∈ arms) :
    Code m plan extra true out := by
  rcases arms with _ | ⟨zero, _ | ⟨one, _ | ⟨_, _⟩⟩⟩
  all_goals try exact code.elim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact code.2.1
  · exact code.2.2

private theorem scheduled_head_info {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    (programs : ReplayBodies m plan extra) {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (rule : Scheduled.Head m.sourceProgram a s b s' spawned) :
    a.toResult = none ∧ spawned = [] ∧ (Code m plan extra true a → Code m plan extra true b) := by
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
          | refPS => exact ⟨rfl, rfl, fun _ => trivial⟩
          | casePS _ found => exact ⟨rfl, rfl, fun code => selected_code code (List.mem_of_getElem? found)⟩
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

private theorem code_of_thread {m : Model} {plan : List ScopeSite} {extra : String → Prop} {a b : Source.Expr} (h : Code m plan extra true a)
    (found : asThread a = .inl b) : Code m plan extra true b := by
  cases result : a.toResult with
  | none =>
    simp only [asThread, result, Sum.inl.injEq] at found
    exact found ▸ h
  | some r => simp [asThread, result] at found

private theorem primitive_code {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    (programs : ReplayBodies m plan extra) {a b : Source.Expr} {s s' : Sparse.State}
    {spawned : List Source.Expr} (code : Code m plan extra true a)
    (actual : Source.PrimStep (Fork.Head m.sourceProgram) a s b s' spawned) :
    spawned = [] ∧ Code m plan extra true b := by
  obtain ⟨frames, redex, reduct, rfl, rfl, head⟩ := actual
  cases head with
  | fork =>
    have no : Code m plan extra true (.fork _) := (fill_code (b := .val [.poison]) frames rfl code).1
    exact no.elim
  | scheduled step =>
    obtain ⟨running, empty, preserves⟩ := scheduled_head_info programs step
    obtain ⟨before, restore⟩ := fill_code (b := reduct) frames running code
    exact ⟨empty, restore (preserves before)⟩

private theorem source_step_code {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    {s s' : Pool} {i : Nat} {e : Source.Expr} {spawned : List Source.Expr}
    (programs : ReplayBodies m plan extra) (found : s.threads[i]? = some (.inl e))
    (code : Code m plan extra true e) (step : Fork.Step m.sourceProgram s i spawned s') :
    spawned = [] ∧ ∀ {out}, s'.threads[i]? = some (.inl out) → Code m plan extra true out := by
  cases step with
  | run lookup actual =>
    cases Option.some.inj (found.symm.trans lookup)
    obtain ⟨rfl, after⟩ := primitive_code programs code actual
    refine ⟨rfl, ?_⟩
    intro out running
    change (s.threads.set i _ ++ [])[i]? = some (.inl out) at running
    rw [List.append_nil, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1] at running
    exact code_of_thread after (Option.some.inj running)

private theorem replay_code {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    {s s' : Pool} {schedule : List Nat}
    (programs : ReplayBodies m plan extra)
    (code : ∀ {e}, s.threads[0]? = some (.inl e) → Code m plan extra true e)
    (run : Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) s schedule s') :
    ∀ {e}, s'.threads[0]? = some (.inl e) → Code m plan extra true e := by
  induction run with
  | refl => exact code
  | @cons p next last i schedule step tail ih =>
    apply ih
    intro e found
    by_cases selected : i = 0
    · subst i
      obtain ⟨_, lookup⟩ := Fork.Finite.selected_lookup (Fork.empty_step_iff.mpr step)
      exact (source_step_code programs lookup (code lookup) (Fork.empty_step_iff.mpr step)).2 found
    · cases step with
      | run atSlot actual =>
        exact code ((List.getElem?_set_ne selected).symm.trans found)

theorem replay_no_fork {m : Model} {plan : List ScopeSite} {extra : String → Prop} {s : Slot}
    (programs : ReplayBodies m plan extra) (code : ∀ {e}, s.1 = .inl e → Code m plan extra true e) :
    ReplayNoFork m.sourceProgram s := by
  intro _ last run e spawned next running step
  have initial : ∀ {out}, (runtimePool s).threads[0]? = some (.inl out) → Code m plan extra true out :=
    fun h => code (Option.some.inj h)
  exact (source_step_code programs (s := runtimePool (.inl e, last.state)) rfl
    (replay_code programs initial run running) step).1

private theorem literal_source_code (m : Model) (plan : List ScopeSite) (extra : String → Prop) (old : Sparse.NumericTag) :
    Code m plan extra true (Allocation.entryExpr (.pointer m.loc old) m.argFS m.argGS false) := by
  simp [Allocation.entryExpr, Allocation.callBody, Allocation.newPlace, Allocation.localBody,
    Allocation.retagPlace, Allocation.callsWith, OpenCall.callExpr, OpenCall.seq, Code]

theorem call_g_code (m : Model) (plan : List ScopeSite) (extra : String → Prop) : Code m plan extra true (callExpr "g" m.argGS) :=
  ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩

private theorem rest_g_code (m : Model) (plan : List ScopeSite) (extra : String → Prop) : Code m plan extra true m.restGS := by
  simp [PhaseScheduler.Model.restGS, OpenCall.afterG, seq,
    Example18.exit, Code]

private theorem at_g_code (m : Model) (plan : List ScopeSite) (extra : String → Prop) : Code m plan extra true m.atGS :=
  ⟨call_g_code m plan extra, rest_g_code m plan extra⟩

private theorem rest_f_code (m : Model) (plan : List ScopeSite) (extra : String → Prop) : Code m plan extra true m.restFS :=
  ⟨⟨trivial, trivial⟩, at_g_code m plan extra⟩

theorem tail_code_using {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    {reads : Sparse.Place → Prop} {pending : Source.Expr → Source.Expr → Prop} {t s : Slot}
    (admit : ∀ {a b}, pending a b → Code m plan extra true b)
    (phase : Readers.PhaseUsing m (fun _ _ => False) pending reads reads t s)
    {e : Source.Expr} (running : s.1 = .inl e) : Code m plan extra true e := by
  cases phase with
  | f impossible => exact impossible.elim
  | copy =>
    cases running
    exact rest_f_code m plan extra
  | deref | write =>
    cases running
    exact ⟨⟨trivial, trivial⟩, at_g_code m plan extra⟩
  | discard =>
    cases running
    exact ⟨trivial, at_g_code m plan extra⟩
  | g pending _ =>
    cases running
    exact ⟨admit pending, rest_g_code m plan extra⟩
  | cleanup phase =>
    cases phase with
    | cleanup => exact code_of_thread (rest_g_code m plan extra) running
    | published | exit | ended => cases running; trivial
    | returned => cases running

private theorem tail_code {m : Model} {plan : List ScopeSite} {depth : Bool} {reads : Sparse.Place → Prop}
    {t s : Slot} (phase : TailAt m reads reads depth t s) {e : Source.Expr} (running : s.1 = .inl e) :
    Code m plan (fun name => depth = true ∧ name = "h") true e := by
  refine tail_code_using (fun {a b} h => ?_) phase running
  cases h with
  | certified _ body =>
    cases body with
    | dispatch => exact call_g_code ..
    | body related => exact callee_code (fun yes => ⟨yes, rfl⟩) related
  | emptyCall => exact call_g_code ..
  | emptyResult => trivial

private theorem entry_code (m : Model) (plan : List ScopeSite) (extra : String → Prop) :
    Code m plan extra true (seq (callExpr "f" m.argFS) m.restFS) :=
  ⟨⟨rfl, .inl ⟨rfl, rfl⟩⟩, rest_f_code m plan extra⟩

private theorem close_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {id : Source.Expr}
    (code : Code m plan extra true id) : Code m plan extra true (closeWith id) :=
  ⟨code, trivial⟩

private theorem frames_code {m : Model} {plan : List ScopeSite} {extra : String → Prop}
    (scopes : List Callee.Read.Scoped.Protected.Nested.Scope) {e : Source.Expr}
    (code : Code m plan extra true e) : Code m plan extra true (Source.fill (frames scopes m.restFS) e) := by
  induction scopes generalizing e with
  | nil => exact ⟨code, rest_f_code m plan extra⟩
  | cons top scopes ih => exact ih ⟨code, close_code trivial⟩

private theorem waiting_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {node : ScopeSite}
    {todo : List ScopeSite} {call : CallId} {e : Source.Expr}
    (waiting : Waiting node todo call e) (member : node ∈ plan) (remaining : ∀ site ∈ todo, site ∈ plan) :
    Code m plan extra true e := by
  cases waiting with
  | bind => exact ⟨trivial, with_id_code member trivial (body_code remaining)⟩
  | dispatch => exact with_id_code member trivial (body_code remaining)
  | retag => exact ⟨⟨trivial, trivial⟩, body_code remaining, close_code trivial⟩

theorem local_code {m : Model} {plan : List ScopeSite} {extra : String → Prop} {reads : Sparse.Place → Prop}
    {t s : Slot} (phase : Local m plan reads t s) {e : Source.Expr} (running : s.1 = .inl e) :
    Code m plan extra true e := by
  cases phase with
  | dispatch =>
    cases running
    exact entry_code m plan extra
  | body frame =>
    cases running
    exact frames_code _ (body_code frame.upcoming)
  | pending waiting pending =>
    cases running
    cases pending with
    | opened frame =>
      exact frames_code _ (waiting_code waiting (frame.upcoming _ (by simp))
        (fun site member => frame.upcoming site (List.mem_cons_of_mem _ member)))
  | tagged frame =>
    cases running
    exact frames_code _ ⟨trivial, body_code frame.upcoming, close_code trivial⟩
  | closing =>
    cases running
    exact frames_code _ (close_code trivial)
  | closed =>
    cases running
    exact frames_code _ ⟨trivial, trivial⟩

theorem literal_replay_no_fork {m : Model} {plan : List ScopeSite} {depth : Bool} {reads : Sparse.Place → Prop}
    (programs : ProgramsAt m plan reads depth) (state : Sparse.State) (old : Sparse.NumericTag) :
    ReplayNoFork m.sourceProgram (Scheduled.initial state m.loc old m.argFS m.argGS false) := by
  apply replay_no_fork (replay_bodies programs)
  intro e running
  cases running
  exact literal_source_code m plan (fun name => depth = true ∧ name = "h") old

theorem phase_replay_in_state {m : Model} {plan : List ScopeSite} {depth : Bool} {reads : Sparse.Place → Prop}
    {t s : Slot} (programs : ProgramsAt m plan reads depth) (phase : PhaseAt m plan reads depth t s)
    (state : Sparse.State) : ReplayNoFork m.sourceProgram (s.1, state) := by
  apply replay_no_fork (replay_bodies programs)
  intro e running
  rcases phase with localPhase | tail
  · exact local_code localPhase running
  · exact tail_code tail running

/-- A checked entry edge rules out a fork at the current focus. Any
nonempty singleton replay takes that same edge first. -/
private theorem replay_before {program : OpenCall.Program} {e out : Source.Expr}
    {state after : Sparse.State}
    (edge : Source.PrimStep (Allocation.Head program) e state out after [])
    (ordinary : ReplayNoFork program (asThread out, after)) :
    ReplayNoFork program (.inl e, state) := by
  intro schedule last run current spawned next found actual
  cases run with
  | refl =>
    cases Option.some.inj found
    obtain ⟨context, _, _, input, output, rule⟩ := edge
    exact Fork.Finite.empty_of_ready rfl ⟨_, _, out, ⟨context, _, _, input, output, .inl rule⟩, rfl⟩ actual
  | cons first rest =>
    cases first with
    | @run _ _ _ lookup step =>
      have bound := (List.getElem?_eq_some_iff.mp lookup).1
      change _ < 1 at bound
      cases Nat.lt_one_iff.mp bound
      cases Option.some.inj lookup
      obtain ⟨_, primitive, actualThread⟩ := step
      obtain ⟨rfl, rfl⟩ := Scheduled.primitive_unique edge primitive
      cases actualThread
      exact ordinary rest found actual

theorem prefix_replay {program : OpenCall.Program} {ref cell : Block} {n : Nat}
    {first last : Slot} (pre : Prefix program ref cell n first last)
    (ordinary : ReplayNoFork program last) : ReplayNoFork program first := by
  induction pre with
  | done => exact ordinary
  | advance checked _ ih =>
    obtain ⟨context, _, _, input, output, rule, _⟩ := checked
    exact replay_before ⟨context, _, _, input, output, rule⟩ (ih ordinary)

theorem prefix_replay_no_fork {m : Model} {plan : List ScopeSite} {depth : Bool} {reads : Sparse.Place → Prop}
    {t s : Slot} {n : Nat} (programs : ProgramsAt m plan reads depth) (pre : PrefixPairFor m (PhaseAt m plan reads depth) n t s) :
    ReplayNoFork m.sourceProgram s := by
  cases pre with
  | pair _ source phase => exact prefix_replay source (phase_replay_in_state programs phase _)

theorem ordinary_replay {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Pool} (programs : Programs m plan reads) (caller : At m plan reads t s) : OrdinaryReplay m s := by
  obtain ⟨_, thread, _, atS, phase⟩ := caller
  intro actual found
  cases Option.some.inj (atS.symm.trans found)
  exact phase_replay_in_state programs phase _

theorem ordinary_replay_prefix {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Pool} {n : Nat} (programs : Programs m plan reads)
    (caller : AtPrefix m plan reads n t s) : OrdinaryReplay m s := by
  obtain ⟨_, thread, _, atS, pre⟩ := caller
  intro actual found
  cases Option.some.inj (atS.symm.trans found)
  exact prefix_replay_no_fork programs pre

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
