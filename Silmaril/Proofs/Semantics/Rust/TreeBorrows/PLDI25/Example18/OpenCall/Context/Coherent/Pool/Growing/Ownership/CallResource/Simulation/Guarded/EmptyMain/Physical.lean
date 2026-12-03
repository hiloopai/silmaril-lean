module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18 Source
open Example18.Entry.Scheduled (Prefix)
open Example18.Entry.Allocation (Head cell)
open Example18.Entry (retagRoot)
open Example18.PhaseScheduler (runtimePool)
open Example18.OpenCall (callExpr seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External (storeThenReturn)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

theorem installed_closed {value : Int} {name : String} {body : OpenCall.Function}
    (found : program value name = some body) :
    ∀ x ∈ OpenCall.Context.freeNames body.body, x = body.parameter := by
  by_cases atMain : name = "main"
  · have same : main = body := Option.some.inj (by simpa [program, atMain] using found)
    subst body
    simp [main, mainBody, atF, OpenCall.Context.freeNames]
  · by_cases atCallee : name = "f"
    · have same : callee value = body := Option.some.inj (by simpa [program, atMain, atCallee] using found)
      subst body
      simp [callee, storeThenReturn, OpenCall.seq, OpenCall.Context.freeNames]
    · simp [program, atMain, atCallee] at found

private theorem pure {table : OpenCall.Program} {s : Sparse.State} {e e' : Source.Expr}
    (red : OpenCall.PureHead table e e') : Head table e s e' s [] :=
  .entry (.openCall (.pure red))

private theorem prim {table : OpenCall.Program} {s s' : Sparse.State} {e e' : Source.Expr}
    (red : Head table e s e' s' []) : PrimStep (Head table) e s e' s' [] :=
  ⟨[], _, _, rfl, rfl, red⟩

private theorem under_let {table : OpenCall.Program} {s s' : Sparse.State} {e e' : Source.Expr}
    (binder : Option String) (tail : Source.Expr) (red : Head table e s e' s' []) :
    PrimStep (Head table) (.letE binder e tail) s (.letE binder e' tail) s' [] :=
  ⟨[.letRhs binder tail], _, _, rfl, rfl, red⟩

/-- The implicit read physically initializes the protected child of the fresh root. -/
theorem retag_run :
    Entry.retag opened address rootTag protector = some protectedState := by
  let root := Entry.Allocation.root rootTag
  let fresh := Entry.newChild [rootTag] writerTag protector
  let child := Entry.reservedChild [rootTag] writerTag protector 0
  have rootByte : root.readAt opened.calls [rootTag, writerTag] 0 =
      some ⟨.initialized, .active⟩ := rfl
  have childByte : fresh.readAt opened.calls [rootTag, writerTag] 0 =
      some ⟨.initialized, .reserved false⟩ := by
    simp [fresh, Entry.newChild, Sparse.Item.readAt, Sparse.Item.effective, accessRelation,
      Sparse.ItemInfo.path, applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  have rootRead : root.read opened.calls [rootTag, writerTag] [0] = some root := by
    simp [Sparse.Item.read, rootByte]
    congr
    funext off
    by_cases here : off = 0
    · subst off
      exact rootByte
    · simp [root, Entry.Allocation.root, here]
  have childRead : fresh.read opened.calls [rootTag, writerTag] [0] = some child := by
    simp [Sparse.Item.read, childByte]
    congr
    funext off
    by_cases here : off = 0
    · subst off
      exact childByte
    · simp [fresh, Entry.newChild, here]
  have readBlocks : (replaceBlock opened.blocks address.1 [root, fresh]).read opened.calls
      ⟨address, writerTag, 1⟩ = some protectedState.blocks := by
    have path : Sparse.tagPath [root.info, fresh.info] writerTag = [rootTag, writerTag] := rfl
    simp [Sparse.Blocks.read, replaceBlock, Sparse.Place.offsets, path, rootRead, childRead]
    refine ⟨.inr rfl, ?_⟩
    funext block
    by_cases here : block = address.1
    · simp only [here, protectedState, retagRoot, replaceBlock]
      rfl
    · simp [protectedState, retagRoot, replaceBlock, here]
  have blocks : opened.blocks address.1 = some [root] := rfl
  have live : protector ∈ opened.calls := by decide
  simp only [Entry.retag, List.contains_iff_mem.mpr live, Bool.not_true, Bool.false_eq_true, ite_false, blocks]
  change (do
    let next ← (replaceBlock opened.blocks address.1 [root, fresh]).read opened.calls ⟨address, writerTag, 1⟩
    some { opened with blocks := next, nextTag := opened.nextTag + 1 }) = some protectedState
  rw [readBlocks]
  rfl

private def refTail : Source.Expr :=
  .letE (some "call") .initCall
    (.letE none (.retag (.var "ptr") (.var "call") .mutable false 1 .fnEntry)
      (atF (.var "ptr")))

private def callTail : Source.Expr :=
  .letE none (.retag publicArg.toExpr (.var "call") .mutable false 1 .fnEntry) (atF publicArg.toExpr)

theorem body_trace (table : OpenCall.Program) :
    Steps (Head table) 8 mainBody Sparse.empty (atF publicArg.toExpr) protectedState := by
  let p := cell Sparse.empty 1
  let allocTail : Source.Expr := .letE (some "ptr") (.ref (.var "cell")) refTail
  let atAlloc : Source.Expr := .letE (some "cell") (.place p) allocTail
  let atRef : Source.Expr := .letE (some "ptr") (.ref (.place p)) refTail
  let atPtr : Source.Expr := .letE (some "ptr") publicArg.toExpr refTail
  let atInit : Source.Expr := .letE (some "call") .initCall callTail
  let callValue : Source.Expr := .val [.callId protector]
  let atCall : Source.Expr := .letE (some "call") callValue callTail
  let retag : Source.Expr := .retag publicArg.toExpr callValue .mutable false 1 .fnEntry
  let atRetag := seq retag (atF publicArg.toExpr)
  let atDiscard := seq (.val [.pointer address writerTag]) (atF publicArg.toExpr)
  have alloc : PrimStep (Head table) mainBody Sparse.empty atAlloc allocated [] :=
    under_let _ _ (.alloc ⟨by simp [Sparse.empty], .inl rfl⟩ rfl)
  have bindPlace : PrimStep (Head table) atAlloc allocated atRef allocated [] := by
    have red : OpenCall.PureHead table atAlloc (allocTail.bindResult (some "cell") (.place p)) :=
      .letPS rfl
    have bound : allocTail.bindResult (some "cell") (.place p) = atRef := by
      simp [allocTail, atRef, refTail, atF, Expr.bindResult, Expr.subst, Result.toExpr]
    rw [bound] at red
    exact prim (pure red)
  have reference : PrimStep (Head table) atRef allocated atPtr allocated [] :=
    under_let _ _ (pure (.refPS p))
  have bindPointer : PrimStep (Head table) atPtr allocated atInit allocated [] := by
    have red : OpenCall.PureHead table atPtr (refTail.bindResult (some "ptr") publicArg) :=
      .letPS rfl
    have bound : refTail.bindResult (some "ptr") publicArg = atInit := by
      simp [refTail, callTail, atInit, atF, Expr.bindResult, Expr.subst, publicArg, Result.toExpr]
    rw [bound] at red
    exact prim (pure red)
  have openCall : PrimStep (Head table) atInit allocated atCall opened [] :=
    under_let _ _ (.entry (.initCallIS allocated))
  have bindCall : PrimStep (Head table) atCall opened atRetag opened [] := by
    have red : OpenCall.PureHead table atCall
        (callTail.bindResult (some "call") (.val [.callId protector])) := .letPS rfl
    have bound : callTail.bindResult (some "call") (.val [.callId protector]) = atRetag := by
      simp [callTail, atRetag, retag, callValue, atF, seq, Expr.bindResult, Expr.subst, publicArg, Result.toExpr]
    rw [bound] at red
    exact prim (pure red)
  have protect : PrimStep (Head table) atRetag opened atDiscard protectedState [] :=
    under_let _ _ (.entry (.retagIS retag_run))
  have discard : PrimStep (Head table) atDiscard protectedState (atF publicArg.toExpr)
      protectedState [] := prim (pure (.letPS (r := .val [.pointer address writerTag]) rfl))
  exact ⟨_, _, alloc, _, _, bindPlace, _, _, reference, _, _, bindPointer,
    _, _, openCall, _, _, bindCall, _, _, protect, _, _, discard, rfl, rfl⟩

private theorem prologue (value : Int) :
    Steps (Head (program value)) 9 (callExpr "main" (.val [.poison])) Sparse.empty
      (atF publicArg.toExpr) protectedState := by
  have dispatch : PrimStep (Head (program value)) (callExpr "main" (.val [.poison]))
      Sparse.empty mainBody Sparse.empty [] := by
    have applied : main.apply (.val [.poison]) = mainBody := by
      simp [OpenCall.Function.apply, main, mainBody, atF, Expr.subst]
    rw [← applied]
    exact prim (pure (.callPS (fn := main) rfl))
  exact ⟨_, _, dispatch, body_trace (program value)⟩

theorem entry_prefix (value : Int) :
    Prefix (program value) 9 (.inl (callExpr "main" (.val [.poison])), Sparse.empty)
      (.inl (atF publicArg.toExpr), protectedState) :=
  Entry.Scheduled.of_steps (prologue value) rfl

theorem reach_ready (value : Int) :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program value)) start (List.replicate 9 0) ready :=
  Entry.Scheduled.prefix_run (entry_prefix value)

private theorem singleton_lookup {a b : Example18.Thread} {i : Nat}
    (lookup : [a][i]? = some b) : i = 0 ∧ a = b := by
  cases i with
  | zero => exact ⟨rfl, Option.some.inj lookup⟩
  | succ i => simp at lookup

private theorem of_open_head {program : OpenCall.Program} {e e' : Source.Expr} {s s' : Sparse.State}
    (edge : Source.PrimStep (OpenCall.Head program) e s e' s' []) :
    Source.PrimStep (Entry.Allocation.Head program) e s e' s' [] := by
  obtain ⟨frames, before, after, input, output, head⟩ := edge
  exact ⟨frames, before, after, input, output, .entry (.openCall head)⟩

private theorem tail_from_trace {program : OpenCall.Program} {e : Source.Expr}
    {r : Source.Result} {s final : Sparse.State} {n : Nat}
    (trace : Source.Steps (OpenCall.Head program) n e s r.toExpr final) :
    let start := runtimePool (asThread e, s)
    let stop := runtimePool (.inr r, final)
    Concurrent.PoolSteps (Activation.Step program) start (List.replicate n 0) stop ∧
      Concurrent.PoolSafe (Activation.Step program) start ∧
      (∀ {schedule : List Nat} {last : Example18.Pool} {result : Source.Result},
        Concurrent.PoolSteps (Activation.Step program) start schedule last →
        last.threads[0]? = some (.inr result) → last = stop) := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := trace
    have resultThread : asThread r.toExpr = .inr r := by cases r <;> rfl
    simp only [resultThread]
    refine ⟨.refl, ?_, ?_⟩
    · intro _ _ run _ _ found
      cases run with
      | refl => cases (singleton_lookup found).2
      | cons first _ =>
        cases first with
        | run found _ => cases (singleton_lookup found).2
    · intro _ _ _ run _
      cases run with
      | refl => rfl
      | cons first _ =>
        cases first with
        | run found _ => cases (singleton_lookup found).2
  | succ n ih =>
    obtain ⟨next, middle, edge, more⟩ := trace
    obtain ⟨run, safe, terminal⟩ := ih more
    have stored : Activation.Step program s e (asThread next) middle :=
      .inl ⟨next, edge, rfl⟩
    have allowed := of_open_head edge
    have running : e.toResult = none := by
      obtain ⟨frames, before, after, input, output, head⟩ := allowed
      exact Entry.Scheduled.running_primitive ⟨frames, before, after, input, output, .inl head⟩
    have selected : asThread e = .inl e := by simp [asThread, running]
    have step : Concurrent.PoolStep (Activation.Step program) (runtimePool (asThread e, s)) 0
        (runtimePool (asThread next, middle)) := .run (by simp [runtimePool, selected]) stored
    have invert {i : Nat} {other : Example18.Pool}
        (actual : Concurrent.PoolStep (Activation.Step program) (runtimePool (asThread e, s)) i other) :
        i = 0 ∧ other = runtimePool (asThread next, middle) := by
      cases actual with
      | run found actual =>
        obtain ⟨rfl, same⟩ := singleton_lookup found
        rw [selected] at same
        cases Sum.inl.inj same
        obtain ⟨out, primitive, rfl⟩ :=
          (Entry.Scheduled.activation_step_iff ⟨_, _, stored⟩).mpr actual
        cases Entry.Scheduled.primitive_unique allowed primitive
        exact ⟨rfl, rfl⟩
    refine ⟨.cons step run, ?_, ?_⟩
    · intro _ _ all _ _ found
      cases all with
      | refl =>
        have same := (singleton_lookup found).2
        rw [selected] at same
        cases Sum.inl.inj same
        exact ⟨_, _, stored⟩
      | cons first rest =>
        obtain ⟨_, rfl⟩ := invert first
        exact safe rest found
    · intro _ _ _ actual returned
      cases actual with
      | refl =>
        have same := (singleton_lookup returned).2
        rw [selected] at same
        cases same
      | cons first rest =>
        obtain ⟨_, rfl⟩ := invert first
        exact terminal rest returned

theorem write_run :
    ProtectedWrite.write oldTree protectedState.calls ⟨address, writerTag, 1⟩ = some writtenTree := by
  have present : (ProtectedWrite.write oldTree protectedState.calls ⟨address, writerTag, 1⟩).isSome = true := by
    simp [ProtectedWrite.write, ProtectedWrite.writeItem, ProtectedWrite.writeAt, oldTree,
      Sparse.Place.offsets, Sparse.Item.effective, Sparse.ItemInfo.path, Entry.Allocation.root,
      Entry.reservedChild, Entry.newChild, accessRelation, applyAccessPerm, applyAccessPermInner,
      Relation.isLocal, afterAccessInit, retagProtector]
  obtain ⟨next, found⟩ := Option.isSome_iff_exists.mp present
  simp [writtenTree, found]

theorem effect_trace {table : OpenCall.Program} (value : Int)
    (found : table "f" = some (callee value)) :
    Source.Steps (OpenCall.Head table) 4 (atF publicArg.toExpr) protectedState
      publicArg.toExpr (written value) := by
  let site := fun rhs => (show Source.Expr from .letE (some "returned") rhs (.var "returned"))
  let store : Source.Expr := .write (.place ⟨address, writerTag, 1⟩) (.val [.integer value])
  let out := publicArg.toExpr
  let body := seq store out
  let rest := seq (.val [.poison]) out
  have dispatch : Source.PrimStep (OpenCall.Head table) (atF out) protectedState
      (site body) protectedState [] := by
    have red : OpenCall.PureHead table (callExpr "f" publicArg) ((callee value).apply publicArg) :=
      .callPS found
    have applied : (callee value).apply publicArg = body := by
      simp [callee, storeThenReturn, OpenCall.Function.apply, Expr.subst, OpenCall.seq, body, store, out]
    exact ⟨[.letRhs (some "returned") (.var "returned")], _, _, rfl, rfl, .pure (applied ▸ red)⟩
  have write : Source.PrimStep (OpenCall.Head table) (site body) protectedState
      (site rest) (written value) [] :=
    ⟨[.letRhs none out, .letRhs (some "returned") (.var "returned")], _, _, rfl, rfl,
      .write rfl (old := .poison) rfl (tree := oldTree) rfl write_run⟩
  have discard : Source.PrimStep (OpenCall.Head table) (site rest) (written value)
      (site out) (written value) [] :=
    ⟨[.letRhs (some "returned") (.var "returned")], _, _, rfl, rfl, .pure (.letPS (r := .val [.poison]) rfl)⟩
  have finish : Source.PrimStep (OpenCall.Head table) (site out) (written value)
      out (written value) [] := by
    have red : OpenCall.PureHead table (site out)
        ((.var "returned" : Source.Expr).bindResult (some "returned") publicArg) := .letPS rfl
    have bound : (.var "returned" : Source.Expr).bindResult (some "returned") publicArg = out := by
      simp [Expr.bindResult, Expr.subst, out]
    rw [bound] at red
    exact ⟨[], _, _, rfl, rfl, .pure red⟩
  exact ⟨_, _, dispatch, _, _, write, _, _, discard, _, _, finish, rfl, rfl⟩

theorem suffix_run (value : Int) :
    Concurrent.PoolSteps (Activation.Step (program value)) ready (List.replicate 4 0) (stop value) :=
  (tail_from_trace (effect_trace (table := program value) value rfl)).1

theorem suffix_safe (value : Int) : Concurrent.PoolSafe (Activation.Step (program value)) ready :=
  (tail_from_trace (effect_trace (table := program value) value rfl)).2.1

theorem suffix_return (value : Int) {schedule : List Nat} {last : Example18.Pool} {result : Source.Result}
    (run : Concurrent.PoolSteps (Activation.Step (program value)) ready schedule last)
    (returned : last.threads[0]? = some (.inr result)) : last = stop value :=
  (tail_from_trace (effect_trace (table := program value) value rfl)).2.2 run returned

theorem stored_value (value : Int) : (stop value).state.heap address = some (.integer value) := by
  simp [stop, written, OpenCall.overwrite]

theorem prologue_wf : Source.StateWF protectedState := by
  have emptyWF : Source.StateWF Sparse.empty := by
    refine ⟨⟨⟨⟨[], ?_⟩, ⟨[], ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Sparse.empty, Sparse.Blocks.layout]
  have allocatedWF : Source.StateWF allocated :=
    Entry.Allocation.state_with_cell_wf emptyWF ⟨by simp [Sparse.empty], .inl rfl⟩ .poison
  let view : HeapletView := ⟨fun _ => False, fun _ _ => False⟩
  let own : CallMap := fun _ => none
  have related : StateRel Eq view own allocated allocated := by
    refine ⟨fun _ => rfl, ?_, rfl, rfl, rfl, ?_, by simp [own], by simp [own, CallMap.uniqueOwner]⟩
    · intro b
      by_cases root : b = address.1
      · subst b
        change ProtectedWrite.SparseTreeEqual _ .forwards [Entry.Allocation.root rootTag]
          [Entry.Allocation.root rootTag]
        intro off
        refine ⟨rfl, ?_⟩
        intro x hx y hy _
        rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
        exact ⟨rfl, .refl _⟩
      · simp [allocated, Entry.Allocation.withCell, Sparse.empty, replaceBlock, root, ProtectorEnd.BlockEqual]
    · exact fun _ _ => Or.inl (fun scalar lookup => ⟨scalar, lookup, rfl⟩)
  obtain ⟨_, _, wt, ws, paired, fresh, below⟩ :=
    Entry.start_entry_call (programT := fun _ => none) (programS := fun _ => none)
      related allocatedWF allocatedWF (by simp [Entry.OwnersBelow, own])
  have rootAt : opened.blocks address.1 = some [Entry.Allocation.root rootTag] := rfl
  obtain ⟨_, _, _, result, _⟩ :=
    Entry.retag_common_root paired wt ws rootAt rootAt rfl rfl fresh
      (Entry.next_call_no_protector allocatedWF) below
  exact result


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
