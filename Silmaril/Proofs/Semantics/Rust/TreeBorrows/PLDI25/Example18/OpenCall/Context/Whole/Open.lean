module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Caller
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

private def Operand (key : String) (e : Source.Expr) : Prop :=
  e = .var key ∨ ∃ r : Source.Result, e = r.toExpr

private theorem result_subst (name : String) (result value : Source.Result) :
    value.toExpr.subst name result = value.toExpr := by
  cases value <;> simp only [Result.toExpr, Expr.subst.eq_17, Expr.subst.eq_18]

private theorem operand_subst {key name : String} {e : Source.Expr} (h : Operand key e) (r : Source.Result) :
    Operand key (e.subst name r) := by
  rcases h with rfl | ⟨v, rfl⟩
  · by_cases same : key = name
    · exact Or.inr ⟨r, by simp [Expr.subst.eq_1, same]⟩
    · exact Or.inl (by simp [Expr.subst.eq_1, same])
  · exact Or.inr ⟨v, result_subst name r v⟩

private theorem operand_unchanged {key name : String} {e : Source.Expr} (h : Operand key e) (r : Source.Result)
    (different : key ≠ name) : e.subst name r = e := by
  rcases h with rfl | ⟨v, rfl⟩
  · simp [Expr.subst.eq_1, different]
  · exact result_subst name r v

private theorem subst_operands (name : String) (r : Source.Result)
    {a f g : Source.Expr} (input : Operand "i" a) (first : Operand "f_closure_arg" f)
    (second : Operand "g_closure_arg" g) (target : Bool) :
    (withOperands a f g target).subst name r =
      withOperands (a.subst name r) (f.subst name r) (g.subst name r) target := by
  by_cases callBinder : name = "c"
  · subst name
    simp [withOperands, Expr.subst.eq_13, Expr.subst.eq_19,
      operand_unchanged input r (by decide : "i" ≠ "c"),
      operand_unchanged first r (by decide : "f_closure_arg" ≠ "c"),
      operand_unchanged second r (by decide : "g_closure_arg" ≠ "c")]
  by_cases localBinder : name = "x"
  · subst name
    simp [withOperands, Expr.subst.eq_13, Expr.subst.eq_19, Expr.subst.eq_20,
      operand_unchanged input r (by decide : "i" ≠ "x"),
      operand_unchanged first r (by decide : "f_closure_arg" ≠ "x"),
      operand_unchanged second r (by decide : "g_closure_arg" ≠ "x")]
  by_cases retagBinder : name = "p"
  · subst name
    cases target <;> simp [withOperands, Entry.Allocation.retagPlace, suffixWith, seq,
      Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_3, Expr.subst.eq_7, Expr.subst.eq_9,
      Expr.subst.eq_10, Expr.subst.eq_11, Expr.subst.eq_13, Expr.subst.eq_17, Expr.subst.eq_19, Expr.subst.eq_20,
      operand_unchanged input r (by decide : "i" ≠ "p"),
      operand_unchanged first r (by decide : "f_closure_arg" ≠ "p"),
      operand_unchanged second r (by decide : "g_closure_arg" ≠ "p")]
  have notCall : "c" ≠ name := fun h => callBinder h.symm
  have notLocal : "x" ≠ name := fun h => localBinder h.symm
  have notRetag : "p" ≠ name := fun h => retagBinder h.symm
  cases target <;>
    simp [withOperands, Entry.Allocation.retagPlace, suffixWith, seq, Expr.subst.eq_1, Expr.subst.eq_2,
      Expr.subst.eq_3, Expr.subst.eq_7, Expr.subst.eq_9, Expr.subst.eq_10, Expr.subst.eq_11,
      Expr.subst.eq_12, Expr.subst.eq_13, Expr.subst.eq_17, Expr.subst.eq_19, Expr.subst.eq_20,
      notCall, notLocal, notRetag]

private theorem close_operands (env : Environment) (pick : Source.Result × Source.Result → Source.Result)
    {a f g : Source.Expr} (input : Operand "i" a) (first : Operand "f_closure_arg" f)
    (second : Operand "g_closure_arg" g) (target : Bool) :
    close (side pick env) (withOperands a f g target) =
      withOperands (close (side pick env) a) (close (side pick env) f) (close (side pick env) g) target := by
  induction env generalizing a f g with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨name, pair⟩ := entry
    change close (side pick tail) ((withOperands a f g target).subst name (pick pair)) = _
    rw [subst_operands name (pick pair) input first second]
    exact ih (operand_subst input _) (operand_subst first _) (operand_subst second _)

theorem close_expression {allowed : Sparse.Place → Prop} {scalar : ScalarRel} {args : ResultRel}
    {view : HeapletView} {owners : CallMap} {loc : Location} {old : Sparse.NumericTag}
    {env : Environment} {t s : Sparse.State}
    (init : Initial allowed scalar args view owners loc old env t s)
    {vf wf vg wg : Source.Result}
    (atF : env.lookup "f_closure_arg" = some (vf, wf)) (atG : env.lookup "g_closure_arg" = some (vg, wg))
    (target : Bool) :
    close (side (if target then Prod.fst else Prod.snd) env) (expression target) =
      Entry.Allocation.entryExpr (.pointer loc old) (if target then vf else wf) (if target then vg else wg) target := by
  unfold expression
  rw [close_operands _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl), close_lookup _ init.input, close_lookup _ atF, close_lookup _ atG]
  cases target <;> rfl

theorem open_example18_at {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag}
    (tables : CallTables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val [])) :
    OpenFrom target source (Initial allowed scalar args view owners loc old)
      (CallerWorld target source scalar) args (expression true) (expression false) := by
  intro env _ t s init
  obtain ⟨vf, wf, atF, relatedF⟩ := init.f
  obtain ⟨vg, wg, atG, relatedG⟩ := init.g
  have left : close (side Prod.fst env) (expression true) =
      Entry.Allocation.entryExpr (.pointer loc old) vf vg true := close_expression init atF atG true
  have right : close (side Prod.snd env) (expression false) =
      Entry.Allocation.entryExpr (.pointer loc old) wf wg false := close_expression init atF atG false
  rw [left, right]
  exact literal_entry_at tables outside zero empty init relatedF relatedG

theorem open_example18 {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag}
    (tables : Tables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : scalar (.integer 0) (.integer 0)) (empty : args (.val []) (.val [])) :
    OpenFrom target source (Initial allowed scalar args view owners loc old)
      (CallerWorld target source scalar) args (expression true) (expression false) :=
  open_example18_at tables.onCalls outside zero empty

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
