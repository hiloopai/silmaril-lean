module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
open Entry.Allocation (Head FreshBlock cell withCell newPlace)

theorem empty_wf : Source.StateWF Sparse.empty := by
  refine ⟨⟨⟨⟨[], ?_⟩, ⟨[], ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Sparse.empty, Sparse.Blocks.layout]

theorem referent_fresh : FreshBlock Sparse.empty.heap 1 := by
  exact ⟨by simp [Sparse.empty], .inl rfl⟩

private theorem prepared_wf : Source.StateWF prepared :=
  Entry.Allocation.state_with_cell_wf empty_wf referent_fresh seed

private theorem public_refl (heap : Sparse.Heap) (loc : Location) : PublicAt Eq heap heap loc :=
  fun v atByte => ⟨v, atByte, rfl⟩

theorem prepared_initial : Initial noWrites Eq Eq view owners referent.location referent.tag bindings prepared prepared := by
  refine ⟨?_, prepared_wf, prepared_wf, ?_, ?_, public_refl _ _, ?_, ?_, rfl, ⟨fArg, fArg, rfl, rfl⟩,
    ⟨gArg, gArg, rfl, rfl⟩⟩
  · refine ⟨fun _ => rfl, ?_, rfl, rfl, rfl, fun loc _ => .inl (public_refl _ loc), ?_, ?_⟩
    · intro b
      by_cases atCell : b = 1
      · subst b
        change ProtectedWrite.SparseTreeEqual _ .forwards [Entry.Allocation.root 0] [Entry.Allocation.root 0]
        intro off
        exact ⟨rfl, fun a ha b hb _ => by
          rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
          exact ⟨rfl, .refl _⟩⟩
      · simp [prepared, withCell, replaceBlock, Sparse.empty, ProtectorEnd.BlockEqual, atCell]
    · simp [owners]
    · simp [CallMap.uniqueOwner, owners]
  · exact ⟨rfl, _, rfl, rfl⟩
  · exact ⟨rfl, _, rfl, rfl⟩
  · simp [Entry.OwnersBelow, owners]
  · exact fun _ h => h.elim

private theorem closed_body_subst (target : Bool) {name : String} (r : Source.Result)
    (external : name = "main_arg" ∨ name = "referent") :
    (closedBody target).subst name r = closedBody target := by
  rcases external with rfl | rfl <;> cases target <;>
    simp [closedBody, arguments, side, close, expression, withOperands, suffixWith,
      Entry.Allocation.retagPlace, OpenCall.seq, fArg, gArg, Result.toExpr,
      Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_3, Expr.subst.eq_7, Expr.subst.eq_8,
      Expr.subst.eq_9, Expr.subst.eq_10, Expr.subst.eq_11, Expr.subst.eq_12, Expr.subst.eq_13,
      Expr.subst.eq_17, Expr.subst.eq_19, Expr.subst.eq_20]

theorem body_subst (target : Bool) (arg : Source.Result) : (body target).subst "main_arg" arg = body target := by
  simp [body, newPlace, OpenCall.seq, Expr.subst.eq_1, Expr.subst.eq_8,
    Expr.subst.eq_10, Expr.subst.eq_13, Expr.subst.eq_17, Expr.subst.eq_20, closed_body_subst target _ (.inl rfl)]

private theorem finish_binding (target : Bool) :
    (closedBody target).bindResult (some "i") (.val [pointer]) = caller target := by
  have closed := close_install Prod.fst arguments (some "i") (.val [pointer], .val [pointer]) (expression target)
  have unchanged : without (some "i") arguments = arguments := rfl
  rw [unchanged] at closed
  change close (side Prod.fst bindings) (expression target) =
    (closedBody target).bindResult (some "i") (.val [pointer]) at closed
  rw [← closed]
  have targetClose := close_expression prepared_initial (vf := fArg) (wf := fArg) (vg := gArg) (wg := gArg) rfl rfl target
  cases target
  · have same : side Prod.snd bindings = side Prod.fst bindings := rfl
    change close (side Prod.snd bindings) (expression false) = caller false at targetClose
    rw [same] at targetClose
    exact targetClose
  · exact targetClose

theorem prepare (table : OpenCall.Program) (target : Bool) :
    Source.Steps (Head table) 7 (body target) Sparse.empty (caller target) prepared := by
  let rest : Source.Expr := .letE (some "i") (.ref (.var "referent")) (closedBody target)
  let atRef : Source.Expr := .letE (some "i") (.ref (.place referent)) (closedBody target)
  let atBind : Source.Expr := .letE (some "i") (.val [pointer]) (closedBody target)
  have allocation := plug_trace (.letRhs (some "referent") rest)
    (Entry.Allocation.steps_new_place (program := table) referent_fresh empty_wf seed)
  have next : rest.bindResult (some "referent") (.place referent) = atRef := by
    simp [rest, atRef, Expr.bindResult, Expr.subst.eq_13, Expr.subst.eq_8, Expr.subst.eq_1,
      Result.toExpr, closed_body_subst target _ (.inr rfl)]
  have bindPlace : Source.PrimStep (Head table)
      (.letE (some "referent") (.place referent) rest) prepared atRef prepared [] :=
    ⟨[], _, _, rfl, next.symm, .entry (.copyBind (.bind rfl))⟩
  have refPlace : Source.PrimStep (Head table) atRef prepared atBind prepared [] :=
    ⟨[.letRhs (some "i") (closedBody target)], _, _, rfl, rfl, .entry (.openCall (.pure (.refPS referent)))⟩
  have bindPointer : Source.PrimStep (Head table) atBind prepared (caller target) prepared [] :=
    ⟨[], _, _, rfl, (finish_binding target).symm, .entry (.copyBind (.bind rfl))⟩
  have tail : Source.Steps (Head table) 3
      (.letE (some "referent") (.place referent) rest) prepared (caller target) prepared :=
    ⟨_, _, bindPlace, _, _, refPlace, _, _, bindPointer, rfl, rfl⟩
  exact trace_append allocation tail

theorem bootstrap (target : Bool) :
    Source.Steps (Head (program target)) 8 startExpr Sparse.empty (caller target) prepared := by
  have applied : (main target).apply (.val [.poison]) = body target :=
    body_subst target (.val [.poison])
  have entry : Source.PrimStep (Head (program target)) startExpr Sparse.empty (body target) Sparse.empty [] :=
    ⟨[], _, _, rfl, applied.symm, .entry (.openCall (.pure (.callPS rfl)))⟩
  exact ⟨_, _, entry, prepare (program target) target⟩

private theorem callee_apply (extra : Bool) (v : Source.Result) :
    (callee extra).apply v = if extra then OpenCall.seq (.val []) v.toExpr else v.toExpr := by
  cases extra <;> simp [callee, OpenCall.Function.apply, OpenCall.seq, Expr.subst.eq_13,
    Expr.subst.eq_17, Expr.subst.eq_1]

theorem helper_tables : Tables (helpers true) (helpers false) noWrites Eq Eq := by
  refine ⟨?_, ⟨callee true, rfl⟩, ⟨callee false, rfl⟩⟩
  intro name fnS lookup
  by_cases atF : name = "f"
  · subst name
    cases Option.some.inj (show some (callee true) = some fnS from lookup)
    refine ⟨callee false, rfl, ?_⟩
    rintro v _ rfl
    simp only [callee_apply, Bool.false_eq_true, ite_false, ite_true]
    exact .sourceLet (r := .val []) (.ret rfl)
  by_cases atG : name = "g"
  · subst name
    cases Option.some.inj (show some (callee false) = some fnS from lookup)
    refine ⟨callee true, rfl, ?_⟩
    rintro v _ rfl
    simp only [callee_apply, Bool.false_eq_true, ite_false, ite_true]
    exact .targetLet (r := .val []) (.ret rfl)
  · simp [helpers, atF, atG] at lookup

theorem tables : CallTables (program true) (program false) noWrites Eq Eq := by
  refine ⟨?_, helper_tables.f, helper_tables.g⟩
  intro name called
  have different : name ≠ "main" := by rcases called with rfl | rfl <;> decide
  simpa only [program, ite_eq_right different] using helper_tables.related name

theorem related_bindings : RelatedEnv Eq (freeNames (expression true) ++ freeNames (expression false)) bindings := by
  constructor
  · intro entry member
    change entry ∈ [("f_closure_arg", fArg, fArg), ("g_closure_arg", gArg, gArg),
      ("i", .val [pointer], .val [pointer])] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  · intro name member
    simp [expression, withOperands, Entry.Allocation.retagPlace, suffixWith, OpenCall.seq, freeNames] at member
    simp [bindings, install, without, arguments]
    grind

theorem main_closed (target : Bool) : freeNames (main target).body = [] := by
  cases target <;>
    simp [main, body, newPlace, closedBody, arguments, side, close, expression, withOperands,
      suffixWith, Entry.Allocation.retagPlace, OpenCall.seq, fArg, gArg, Result.toExpr, freeNames,
      Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_3, Expr.subst.eq_7, Expr.subst.eq_8,
      Expr.subst.eq_9, Expr.subst.eq_10, Expr.subst.eq_11, Expr.subst.eq_12, Expr.subst.eq_13,
      Expr.subst.eq_17, Expr.subst.eq_19, Expr.subst.eq_20]

theorem main_match :
    AtAll (program true) (program false) MainWorld Eq startExpr Sparse.empty startExpr Sparse.empty := by
  have tail := open_example18_at tables (fun _ bad => bad.elim) rfl rfl bindings related_bindings
    prepared prepared prepared_initial
  have atT : close (side Prod.fst bindings) (expression true) = caller true :=
    close_expression prepared_initial rfl rfl true
  have atS : close (side Prod.snd bindings) (expression false) = caller false :=
    close_expression prepared_initial rfl rfl false
  rw [atT, atS] at tail
  obtain ⟨rank, tailAt⟩ := tail
  exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.prepend_prefix allocation_step allocation_step Entry.Scheduled.primitive_unique
    (fun left right => Or.inr ⟨_, _, _, left, right⟩)
    ⟨rank, fun n => Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.widen_match Or.inl (tailAt n)⟩ (bootstrap true) (bootstrap false)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
