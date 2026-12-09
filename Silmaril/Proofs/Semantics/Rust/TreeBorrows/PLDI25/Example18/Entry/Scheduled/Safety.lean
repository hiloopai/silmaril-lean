module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled hiding Head
open PhaseScheduler (Model Slot runtimePool entryS entryT RelatedPrograms)
open Concurrent (PoolSafe PoolSteps PoolStep)

private theorem result_grammar (m : Model) (r : Source.Result) : SourceContinuation m r.toExpr := by
  cases r <;> trivial

private theorem result_roundtrip (r : Source.Result) : r.toExpr.toResult = some r := by
  cases r <;> rfl

private theorem result_equiv {a b : Source.Result} (eq : a.toExpr = b.toExpr) : a = b := by
  simpa only [result_roundtrip, Option.some.injEq] using congrArg Expr.toResult eq

private theorem frame_running (f : Source.Frame) (e : Source.Expr) : (f.fill e).toResult = none := by
  cases f <;> rfl

private theorem frame_grammar {m : Model} {a b : Source.Expr} {f : Source.Frame}
    (nonresult : a.toResult = none) (input : SourceContinuation m (f.fill a)) :
    SourceContinuation m a ∧ (SourceContinuation m b → SourceContinuation m (f.fill b)) := by
  cases f <;> simp only [Source.Frame.fill, SourceContinuation] at input ⊢
  case callL =>
    rcases input with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases nonresult
  case callR =>
    rcases input with ⟨_, eq⟩ | ⟨_, eq⟩ <;>
      rw [eq, result_roundtrip] at nonresult <;> cases nonresult
  case writeL => exact ⟨input.1, fun h => ⟨h, input.2⟩⟩
  case writeR => exact ⟨input.2, fun h => ⟨input.1, h⟩⟩
  case letRhs => exact ⟨input.2.1, fun h => ⟨input.1, h, input.2.2⟩⟩
  all_goals exact ⟨input, id⟩

private theorem fill_grammar {m : Model} {a b : Source.Expr} (k : List Source.Frame)
    (nonresult : a.toResult = none) (input : SourceContinuation m (Source.fill k a)) :
    SourceContinuation m a ∧ (SourceContinuation m b → SourceContinuation m (Source.fill k b)) := by
  induction k generalizing a b with
  | nil => exact ⟨input, fun h => h⟩
  | cons f rest ih =>
    change SourceContinuation m (Source.fill rest (f.fill a)) at input
    obtain ⟨h, restoreRest⟩ := ih (b := f.fill b) (frame_running f a) input
    obtain ⟨aOk, restoreFrame⟩ := frame_grammar (b := b) nonresult h
    exact ⟨aOk, fun h => restoreRest (restoreFrame h)⟩

theorem continuation_focus {m : Model} {a : Source.Expr} (k : List Source.Frame)
    (running : a.toResult = none) (input : SourceContinuation m (Source.fill k a)) :
    SourceContinuation m a :=
  (fill_grammar (b := a) k running input).1

private theorem body_grammar {m : Model} {eT eS : Source.Expr}
    (body : Callee.Body m.allowed m.scalarRel m.resultRel eT eS) :
    SourceContinuation m eS := by
  induction body with
  | ret => exact result_grammar _ _
  | store _ _ _ ih => exact ⟨rfl, ⟨trivial, trivial⟩, ih⟩
  | targetLet _ ih => exact ih
  | sourceLet _ ih => exact ⟨rfl, result_grammar _ _, ih⟩

private theorem call_grammar {m : Model} {name : String} {arg : Source.Result}
    {fn : OpenCall.Function} (programs : RelatedPrograms m)
    (lookup : m.sourceProgram name = some fn)
    (input : SourceContinuation m (OpenCall.callExpr name arg)) :
    SourceContinuation m (fn.apply arg) := by
  simp only [OpenCall.callExpr, SourceContinuation, Expr.val.injEq, List.cons.injEq,
    Sparse.Scalar.function.injEq, and_true] at input
  rcases input with ⟨rfl, argEq⟩ | ⟨rfl, argEq⟩
  · rw [result_equiv argEq]
    obtain ⟨fnT, _, bodies⟩ := programs.tables "f" fn lookup
    exact body_grammar (bodies _ _ programs.argsF)
  · rw [result_equiv argEq]
    obtain ⟨fnT, _, bodies⟩ := programs.tables "g" fn lookup
    exact body_grammar (bodies _ _ programs.argsG)

private theorem let_grammar {m : Model} {x : Option String} {rhs body : Source.Expr} {r : Source.Result}
    (input : SourceContinuation m (.letE x rhs body)) :
    SourceContinuation m (body.bindResult x r) := by
  obtain ⟨rfl, _, h⟩ := input
  exact h

private theorem head_grammar {m : Model} {a b : Source.Expr} {s next : Sparse.State}
    (programs : RelatedPrograms m) (rule : Entry.Scheduled.Head m.sourceProgram a s b next [])
    (input : SourceContinuation m a) : SourceContinuation m b := by
  rcases rule with rule | (rule | rule) | rule
  · cases rule with
    | alloc => exact input.elim
    | entry rule =>
      cases rule with
      | initCallIS => exact input.elim
      | retagIS => exact input.elim
      | copyBind copy =>
        cases copy with
        | bind => exact let_grammar input
        | copyPositive | copyZero => trivial
      | openCall rule =>
        cases rule with
        | pure pureRule =>
          cases pureRule with
          | callPS lookup => exact call_grammar programs lookup input
          | letPS => exact let_grammar input
          | refPS => exact input.elim
          | casePS => exact input.elim
        | write => trivial
  · cases rule with
    | letPS => exact let_grammar input
    | headImpure exp _ => cases exp <;> trivial
  · cases rule with
    | letPS => exact let_grammar input
    | headImpure exp _ => cases exp; trivial
  · cases rule with
    | copyBind copy =>
      cases copy with
      | bind => exact let_grammar input
      | copyPositive | copyZero => trivial
    | derefPS => trivial

private theorem no_entry_event {m : Model} {e : Source.Expr} (event : EntryEvent e) :
    e.toResult = none ∧ ¬ SourceContinuation m e := by
  cases event <;> exact ⟨rfl, id⟩

theorem continuation_step {m : Model} {e : Source.Expr} {s next : Sparse.State} {thread : Thread}
    (programs : RelatedPrograms m) (input : SourceContinuation m e)
    (step : Step m.sourceProgram s e thread next) :
    Activation.Step m.sourceProgram s e thread next ∧
      ∀ e', thread = .inl e' → SourceContinuation m e' := by
  constructor
  · rcases step_coverage step with active | ⟨⟨k, redex, eq, event⟩, _⟩
    · exact active
    · obtain ⟨running, forbidden⟩ := no_entry_event (m := m) event
      exact (forbidden (fill_grammar (b := redex) k running (eq ▸ input)).1).elim
  · obtain ⟨out, ⟨k, redex, reduct, rfl, rfl, rule⟩, rfl⟩ := step
    have running : redex.toResult = none :=
      Source.prim_step_result_stuck (bounds m.sourceProgram) ⟨[], _, _, rfl, rfl, rule⟩
    obtain ⟨redexOk, restore⟩ := fill_grammar (b := reduct) k running input
    intro e' eq
    cases h : (Source.fill k reduct).toResult with
    | none =>
      have outEq : Source.fill k reduct = e' := by simpa [asThread, h] using eq
      exact outEq ▸ restore (head_grammar programs rule redexOk)
    | some result => simp [asThread, h] at eq

private theorem reserved_grammar (m : Model) (s : Sparse.State) :
    ∀ e, (entryS m s).1 = .inl e → SourceContinuation m e := by
  intro e running
  have eq : OpenCall.seq (OpenCall.callExpr "f" m.argFS) m.restFS = e := Sum.inl.inj running
  subst e
  exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, rfl, ⟨trivial, trivial⟩,
    rfl, Or.inr ⟨rfl, rfl⟩, rfl, ⟨trivial, trivial⟩, rfl, trivial, rfl, trivial, trivial⟩

private def PoolSyntax (m : Model) (p : Pool) : Prop :=
  ∀ {i : Nat} {e : Source.Expr}, p.threads[i]? = some (.inl e) → SourceContinuation m e

private theorem reserved_pool_grammar (m : Model) (s : Sparse.State) :
    PoolSyntax m (runtimePool (entryS m s)) := by
  intro i e h
  cases i with
  | zero => exact reserved_grammar m s e (Option.some.inj h)
  | succ i => simp [runtimePool] at h

private theorem restrict_steps {m : Model} (programs : RelatedPrograms m)
    {first last : Pool} {schedule : List Nat}
    (run : PoolSteps (Step m.sourceProgram) first schedule last) (input : PoolSyntax m first) :
    PoolSteps (Activation.Step m.sourceProgram) first schedule last ∧ PoolSyntax m last := by
  induction run with
  | refl => exact ⟨.refl, input⟩
  | @cons pool _ _ index _ one _ ih =>
    cases one with
    | @run expr next state lookup step =>
      obtain ⟨active, preserve⟩ := continuation_step programs (input lookup) step
      have after : PoolSyntax m (pool.replace index next state) := by
        intro i expr atSlot
        simp only [Concurrent.Pool.replace] at atSlot
        by_cases same : i = index
        · subst i
          have bound := List.getElem?_eq_some_iff.mp lookup
          rw [List.getElem?_set_self bound.1] at atSlot
          exact preserve expr (Option.some.inj atSlot)
        · rw [List.getElem?_set_ne (Ne.symm same)] at atSlot
          exact input atSlot
      obtain ⟨suffix, out⟩ := ih after
      exact ⟨.cons (.run lookup active) suffix, out⟩

theorem reserved_steps_iff {m : Model} {s : Sparse.State} (programs : RelatedPrograms m)
    {schedule : List Nat} {last : Pool} :
    PoolSteps (Step m.sourceProgram) (runtimePool (entryS m s)) schedule last ↔
      PoolSteps (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) schedule last :=
  ⟨fun run => (restrict_steps programs run (reserved_pool_grammar m s)).1, Adequacy.lift_run⟩

theorem source_handoff_safe {m : Model} {s : Sparse.State} {first : Slot} {n : Nat}
    (programs : RelatedPrograms m) (entryRun : Prefix m.sourceProgram n first (entryS m s))
    (safe : PoolSafe (Step m.sourceProgram) (runtimePool first)) :
    PoolSafe (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) := by
  intro schedule last run i expr atSlot
  have fromHandoff := Adequacy.lift_run run
  have reachable := Adequacy.append_steps (Adequacy.prefix_run entryRun) fromHandoff
  obtain ⟨next, state, step⟩ := safe reachable atSlot
  have grammar : PoolSyntax m last := (restrict_steps programs fromHandoff (reserved_pool_grammar m s)).2
  exact ⟨next, state, (continuation_step programs (grammar atSlot) step).1⟩

theorem source_return_iff {m : Model} {s : Sparse.State} {first : Slot} {n : Nat}
    (programs : RelatedPrograms m) (entryRun : Prefix m.sourceProgram n first (entryS m s))
    {schedule : List Nat} {last : Pool} {value : Source.Result} :
    (PoolSteps (Step m.sourceProgram) (runtimePool first) schedule last ∧
      last.threads[0]? = some (.inr value)) ↔
    ∃ tail, schedule = List.replicate n 0 ++ tail ∧
      PoolSteps (Activation.Step m.sourceProgram) (runtimePool (entryS m s)) tail last ∧
      last.threads[0]? = some (.inr value) := by
  constructor
  · rintro ⟨run, returned⟩
    obtain ⟨tail, eq, after⟩ := Adequacy.prefix_return entryRun run returned
    exact ⟨tail, eq, (reserved_steps_iff programs).mp after, returned⟩
  · rintro ⟨tail, rfl, run, returned⟩
    exact ⟨Adequacy.append_steps (Adequacy.prefix_run entryRun) ((reserved_steps_iff programs).mpr run),
      returned⟩

theorem init_call_refines {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : Entry.RootReferent t loc old) (rootS : Entry.RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : Entry.OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : Concurrent.PoolSafe (Step programS)
      (PhaseScheduler.runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS,
      let m := model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix programT 12 target (PhaseScheduler.entryT m atFT) ∧
      Prefix programS 12 source (PhaseScheduler.entryS m atFS) ∧
      Reserved m atFT atFS ∧
      Concurrent.PoolSafe (Activation.Step programS) (PhaseScheduler.runtimePool (PhaseScheduler.entryS m atFS)) ∧
      Refinement m target source := by
  obtain ⟨block, atFT, atFS, targetEntry, sourceEntry, reserved, refineFromHandoff⟩ :=
    init_call_adequacy related wfT wfS rootT rootS publicByte bounds tables argsF argsG writes otherBlocks zeroRel
  let m := model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have handoffSafe : PoolSafe (Activation.Step programS) (runtimePool (entryS m atFS)) :=
    source_handoff_safe reserved.programs sourceEntry safe
  exact ⟨block, atFT, atFS, targetEntry, sourceEntry, reserved, handoffSafe, refineFromHandoff handoffSafe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Safety
