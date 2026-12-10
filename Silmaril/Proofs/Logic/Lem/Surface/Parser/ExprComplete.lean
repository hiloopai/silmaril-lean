module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.BinderComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.InfixComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.AtomComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem field_read {read n x} (ih : NestedExpr ts read n) (h : ExprSyntax ts .field i x j)
    (hn : j-i ≤ n+1) (he : FieldEnd ts j) : Reads (fieldExpr read) ts i x j := by
  cases h with
  | field hx =>
    simp only [Reads,fieldExpr,run_bind_ok (atom_read ih hx hn he.1),run_bind_ok (accept_no he.2.1),
      run_bind_ok (accept_no he.2.2),Bool.false_eq_true,↓reduceIte]
    rfl
  | select hx hd hp hc =>
    have hv := atom_read ih hx (by have := hp.covers.choose_spec.1; omega) (in_bounds hd.choose_spec)
    have ht := path_complete hp he.1 he.2.1
    simp only [Reads,fieldExpr,run_bind_ok hv,run_bind_ok (accept_yes hd),↓reduceIte,run_bind_ok ht]
    rw [← current_start hx.covers,current_start hc,finish_cover hc]
  | index hx ha hm hr =>
    have := hm.progress
    have hv := atom_read ih hx (by omega) (in_bounds ha.choose_spec)
    have ht := length_complete hm (in_bounds hr) (excludes hr (by simp)) (excludes hr (by simp))
    have hd := excludes (op := ".") ha.choose_spec (by simp)
    have hh := excludes (op := ".") hr (by simp)
    obtain ⟨g,hr⟩ := hr
    simp only [Reads,fieldExpr,run_bind_ok hv,run_bind_ok (accept_no hd),run_bind_ok (accept_yes ha),
      Bool.false_eq_true,↓reduceIte,run_bind_ok ht,run_bind_ok (accept_no hh),pure_bind,
      run_bind_ok (expect_yes ⟨_,g,hr⟩),finish_run _ _ hr]
  | slice hx ha hm hd hd' hy hr =>
    have := hm.progress
    have := hy.progress
    have hv := atom_read ih hx (by omega) (in_bounds ha.choose_spec)
    have ht := length_complete hm (in_bounds hd.choose_spec) (excludes hd.choose_spec (by simp))
      (excludes hd.choose_spec (by simp))
    have hh := length_complete hy (in_bounds hr) (excludes hr (by simp)) (excludes hr (by simp))
    have hf := excludes (op := ".") ha.choose_spec (by simp)
    obtain ⟨g,hr⟩ := hr
    simp only [Reads,fieldExpr,run_bind_ok hv,run_bind_ok (accept_no hf),run_bind_ok (accept_yes ha),
      Bool.false_eq_true,↓reduceIte,run_bind_ok ht,run_bind_ok (accept_yes hd),run_bind_ok (expect_yes hd'),
      run_bind_ok hh,pure_bind,run_bind_ok (expect_yes ⟨_,g,hr⟩),finish_run _ _ hr]

private theorem series_snoc {α} {r : Nat → α → Nat → Prop} {xs x k}
    (h : Series Eq r i xs j) (hx : r j x k) : Series Eq r i (xs ++ [x]) k := by
  induction h with
  | nil => exact .cons rfl hx .nil
  | cons he hy _ ih => exact .cons he hy (ih hx)

private theorem app_fields {j x} (h : ExprSyntax ts .app i x j) :
    ∃ f k xs, ExprSyntax ts .field i f k ∧ Series Eq (ExprSyntax ts .field) k xs j ∧
      xs.foldl (join ExprNode.app) f = x := by
  cases h with
  | app hx => exact ⟨_,_,[],hx,.nil,rfl⟩
  | apply hx hy =>
    obtain ⟨f,k,xs,hf,hs,rfl⟩ := app_fields hx
    exact ⟨f,k,_,hf,series_snoc hs hy,by simp⟩
termination_by j
decreasing_by exact hy.covers.1

private theorem field_starts {x} (h : ExprSyntax ts .field i x j) : FieldEnd ts i := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h.covers
  have hh := expr_first h
  refine ⟨in_bounds ht,at_exclude ?_,at_exclude ?_⟩ <;> intro he <;> rw [he] at hh <;> contradiction

private theorem fields_read {read n xs} (ih : NestedExpr ts read n) (h : Series Eq (ExprSyntax ts .field) i xs j)
    (hn : j-i ≤ n+1) (hf : ApplicationEnd ts j) :
    i ≤ j ∧ FieldEnd ts i ∧ Reads (many fieldStart (fieldExpr read)) ts i xs j := by
  obtain ⟨he,hh⟩ := application_end hf
  obtain ⟨hi,ht,hs⟩ := series_context (boundary := FieldEnd ts)
    (next := fun a x b => a < b ∧ Reads fieldStart ts a true a ∧ Reads (fieldExpr read) ts a x b)
    h (by rintro _ _ _ _ rfl hx; exact ⟨by omega,hx.covers.1,field_starts hx⟩) he
    (fun _ _ _ hx ha hb he =>
      ⟨hx.covers.1,(show FieldFirst _ = true from expr_first hx) ▸ fieldStart_eq,field_read ih hx (by omega) he⟩)
  exact ⟨hi,ht,many_complete (by rintro _ _ _ _ rfl h; exact h) hs he.1 (hh ▸ fieldStart_eq)⟩

private theorem app_read {n} (ih : NestedExpr ts (exprP n) n) : AppReader ts n := by
  intro i x j h hn he
  obtain ⟨f,k,xs,hf,hs,rfl⟩ := app_fields h
  obtain ⟨hle,hk,ht⟩ := fields_read ih hs (by have := hf.covers.1; omega) he
  have hv := field_read ih hf (by omega) hk
  rw [Reads,application,run_bind_ok hv,run_bind_ok ht]
  rfl

private theorem expr_fuel (n : Nat) : NestedExpr ts (exprP n) n := by
  induction n with
  | zero => intro _ _ _ _ _ h hn; have := h.covers.1; omega
  | succ n ih => exact infix_read ih (app_read ih) (fun _ _ _ => right_read ih)

theorem exprP_complete {p r x n} (h : ExprSyntax ts (.op p r) i x j) (hn : j-i ≤ n)
    (ha : ApplicationEnd ts j) (hs : InfixStop ts j p) (hr : r = true → InfixStop ts j 1) :
    Reads (exprP n p r) ts i x j := expr_fuel n _ _ _ _ _ h hn r id ha hs hr

theorem expr_complete {x} (h : ExprSyntax ts .full i x j) (hf : ExprEnd ts j) : Reads expr ts i x j := by
  rw [Reads,expr,run_bind_ok remaining_run]
  exact full_read (expr_fuel (ts.size-i)) h (by have := delimited_bound hf.1; omega) hf

theorem fieldArgs_complete {xs} (h : Series Eq (ExprSyntax ts .field) i xs j) (hf : ApplicationEnd ts j) :
    Reads fieldArgs ts i xs j := by
  rw [Reads,fieldArgs,run_bind_ok remaining_run]
  exact (fields_read (expr_fuel (ts.size-i)) h (by have := delimited_bound hf; omega) hf).2.2

end Silmaril.Proofs.Logic.Lem.Surface.Parser
