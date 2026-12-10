module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.PatternComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem either_read {k : Bool} {a b} (h : SymbolAt ts i (if k then a else b)) (he : a ≠ b) :
    Reads (eitherSym a b) ts i k (i+1) := by
  cases k
  · change SymbolAt ts i b at h
    have hf : ¬ SymbolAt ts i a := excludes h.choose_spec (by simp [Ne.symm he])
    simp only [Reads,eitherSym,run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte,run_bind_ok (accept_yes h)]
    rfl
  · change SymbolAt ts i a at h
    rw [Reads,eitherSym,run_bind_ok (accept_yes h)]
    rfl

private theorem binder_lt {x} (h : QuantBinder ts i x j) : i < j := by
  cases h with
  | name h => exact h.covers.1
  | domain _ hp _ he _ => have := hp.covers.1; have := he.covers.1; omega

private theorem binders_le {xs} (h : Series Eq (QuantBinder ts) i xs j) : i ≤ j :=
  series_le h (fun _ _ e => Nat.le_of_eq e) (fun _ _ _ hx => Nat.le_of_lt (binder_lt hx))

private theorem binder_read {read n x} (ih : NestedExpr ts read n)
    (h : QuantBinder ts i x j) (hn : j-i ≤ n) :
    Reads binderTest ts i true i ∧ Reads (binderItem (read 1 true)) ts i x j := by
  cases h with
  | name hx =>
    have ht := nameStart_yes hx
    constructor
    · simp only [Reads,binderTest,run_bind_ok ht,run_bind_ok atSym_run,Bool.true_or]; rfl
    · simp only [Reads,binderItem,run_bind_ok ht,↓reduceIte,run_bind_ok (name_complete hx)]; rfl
  | @domain set _ _ _ _ _ hl hp hd hx hr =>
    have hb := nameStart_paren hl.choose_spec (pat_nonop (pat_first hp))
    have ht : PatternEnd ts _ := .inr ⟨_,hd,by cases set <;> simp⟩
    have hv := full_read ih hx (by have := hp.covers.1; omega) (expr_end_symbol hr (by decide) (by decide))
    constructor
    · simp only [Reads,binderTest,run_bind_ok hb,run_bind_ok (test_yes hl)]; rfl
    · simp only [Reads,binderItem,run_bind_ok hb,Bool.false_eq_true,↓reduceIte,run_bind_ok (expect_yes hl),
        run_bind_ok (pat_complete hp ht),run_bind_ok (either_read hd (by simp)),run_bind_ok hv,run_bind_ok (expect_yes hr)]
      rfl

private theorem binders_read {read n xs op} (ih : NestedExpr ts read n)
    (h : Series Eq (QuantBinder ts) i xs j) (hne : xs ≠ []) (hn : j-i ≤ n)
    (he : SymbolAt ts j op) (ho : op ≠ "(") : Reads (binders (read 1 true)) ts i xs j := by
  have hf : Reads binderTest ts j false j := by
    have hb := nameStart_no he.choose_spec (by simp) (by simp [ho])
    have hh := test_no (excludes he.choose_spec (op := "(") (by simp [ho]))
    simp only [Reads,binderTest,run_bind_ok hb,run_bind_ok hh]; rfl
  obtain ⟨_,_,hs⟩ := series_context (boundary := fun _ => True)
    (next := fun a x b => a < b ∧ Reads binderTest ts a true a ∧ Reads (binderItem (read 1 true)) ts a x b)
    h (by rintro _ _ _ _ rfl hx; exact ⟨by omega,binder_lt hx,trivial⟩) trivial
    (fun _ _ _ hx ha hb _ => ⟨binder_lt hx,binder_read ih hx (by omega)⟩)
  cases hs with
  | nil => contradiction
  | cons hc hx hs =>
    cases hc
    have ht := many_complete (test := binderTest) (p := binderItem (read 1 true))
      (by rintro _ _ _ _ rfl ht; exact ht) hs (in_bounds he.choose_spec) hf
    change Reads (someItems binderTest (binderItem (read 1 true))) ts _ _ _
    rw [Reads,someItems,run_bind_ok hx.2.2,run_bind_ok ht]
    rfl

private theorem binding_lt {b r} (h : BindingSyntax ts (Full ts) r i b j) : i < j := by
  cases h with
  | bind hx hy _ he => have := head_le hx; have := ann_le hy; have := (expr_covers he).1; omega

private theorem right_read {read n x} (ih : NestedExpr ts read n)
    (h : ExprSyntax ts .right i x j) (hn : j-i ≤ n+1) (hf : ExprEnd ts j) :
    Reads (rightExpr (read 1 true)) ts i x j := by
  cases h with
  | ite ht hc ha hy hb hx =>
    have := hc.covers.1
    have := hy.covers.1
    have := hx.covers.1
    have h1 := full_read ih hc (by omega) (expr_end_symbol ha (by decide) (by decide))
    have h2 := full_read ih hy (by omega) (expr_end_symbol hb (by decide) (by decide))
    have h3 := full_read ih hx (by omega) hf
    obtain ⟨g,ht⟩ := ht
    simp only [Reads,rightExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,ht,Option.getD_some,
      run_bind_ok next_run,run_bind_ok h1,run_bind_ok (expect_yes ha),run_bind_ok h2,run_bind_ok (expect_yes hb),
      run_bind_ok h3,pure_bind,finish_last hx.covers]
  | lambda ht hne hs ha hx =>
    have hv := atomicPats_complete hs hne (.inr ⟨_,ha,by simp⟩)
    have he := full_read ih hx (by have := pats_le hs; omega) hf
    obtain ⟨g,ht⟩ := ht
    simp only [Reads,rightExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,ht,Option.getD_some,
      run_bind_ok next_run,run_bind_ok hv,run_bind_ok (expect_yes ha),run_bind_ok he,pure_bind,finish_last hx.covers]
  | letIn ht hb ha hx =>
    have := binding_lt hb
    have := hx.covers.1
    have hv := binding_complete (rhs := read 1 true) hb (fun _ _ hi hy =>
      full_read ih hy (by omega) (expr_end_symbol ha (by decide) (by decide)))
    have he := full_read ih hx (by omega) hf
    obtain ⟨g,ht⟩ := ht
    simp only [Reads,rightExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,ht,Option.getD_some,
      run_bind_ok next_run,run_bind_ok hv,run_bind_ok (expect_yes ha),run_bind_ok he,pure_bind,finish_last hx.covers]
  | @quant all _ _ _ _ _ _ ht hne hs ha hx =>
    have := binders_le hs
    have := hx.covers.1
    have hu := either_read ⟨_,ht⟩ (by simp)
    have hv := binders_read ih hs hne (by omega) ha (by simp)
    have he := full_read ih hx (by omega) hf
    obtain ⟨g,ht⟩ := ht
    cases all <;> simp only [Reads,rightExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,
      ht,Option.getD_some,Bool.false_eq_true,↓reduceIte]
    all_goals
      split <;> try (rename_i h; simp at h)
      simp only [bind_assoc,run_bind_ok hu,run_bind_ok hv,run_bind_ok (expect_yes ha),run_bind_ok he,
        pure_bind,finish_last hx.covers]

private theorem branch_lt {x} (h : Branch ts i x j) : i < j := by
  cases h with | arm hp _ he => have := hp.covers.1; have := he.covers.1; omega

private theorem branch_read {read n x} (ih : NestedExpr ts read n)
    (h : Branch ts i x j) (hn : j-i ≤ n) (he : ExprEnd ts j) :
    Reads (armItem (read 1 true)) ts i x j := by
  cases h with
  | arm hp ha hx =>
    have hv := pat_complete hp (.inr ⟨_,ha,by simp⟩)
    have ht := full_read ih hx (by have := hp.covers.1; omega) he
    rw [Reads,armItem,run_bind_ok hv,run_bind_ok (expect_yes ha),run_bind_ok ht]
    rfl

private theorem branches_le {xs} (h : Branches ts i xs j) : i ≤ j := by
  cases h with
  | arms ha hx hs =>
    have := series_le hs (by rintro _ _ ⟨_,rfl⟩; omega) (fun _ _ _ hx => Nat.le_of_lt (branch_lt hx))
    have := branch_lt hx
    rcases ha with he | ⟨_,he⟩ <;> omega

private theorem arms_read {read n xs} (ih : NestedExpr ts read n)
    (h : Branches ts i xs j) (hn : j-i ≤ n) (he : SymbolAt ts j "end") :
    Reads (arms (read 1 true)) ts i xs (j+1) := by
  cases h with
  | arms ha hx hs =>
    have hl := branch_lt hx
    rename_i head _ _ _
    have hh : ∃ b, Reads (accept "|") ts i b head ∧ i ≤ head := by
      rcases ha with rfl | ⟨h,rfl⟩
      · refine ⟨false,accept_no ?_,by omega⟩
        cases hx with | arm hp => exact pat_excludes hp rfl
      · exact ⟨true,accept_yes h,by omega⟩
    obtain ⟨_,ha,hi⟩ := hh
    obtain ⟨hk,hf,hs⟩ := series_context (boundary := ExprEnd ts)
      (next := fun a x b => a < b ∧ Reads (armItem (read 1 true)) ts a x b) hs
      (by rintro _ _ _ _ ⟨hb,rfl⟩ hx; exact ⟨by omega,branch_lt hx,expr_end_symbol hb (by decide) (by decide)⟩)
      (expr_end_symbol he (by decide) (by decide))
      (fun _ _ _ hx ha hb hf => ⟨branch_lt hx,branch_read ih hx (by omega) hf⟩)
    have ht := many_complete (test := accept "|") (p := armItem (read 1 true))
      (by rintro _ _ _ _ ⟨hb,rfl⟩ ⟨hi,hv⟩; exact ⟨by omega,accept_yes hb,hv⟩) hs
      (in_bounds he.choose_spec) (accept_no (excludes he.choose_spec (by simp)))
    have hv := branch_read ih hx (by omega) hf
    rw [Reads,arms,run_bind_ok ha,sepBy1,someItems,bind_assoc,run_bind_ok hv,bind_assoc,run_bind_ok ht,
      pure_bind,run_bind_ok (expect_yes he)]
    rfl

private theorem do_lt {x} (h : DoBind ts i x j) : i < j := by
  cases h with | bind hp _ he _ => have := hp.covers.1; have := he.covers.1; omega

private theorem do_read {read n xs} (ih : NestedExpr ts read n)
    (h : Series Eq (DoBind ts) i xs j) (hn : j-i ≤ n) (he : SymbolAt ts j "in") :
    i ≤ j ∧ (i < ts.size ∧ ¬ SymbolAt ts i ".") ∧ Reads (many patternStart (doItem (read 1 true))) ts i xs j := by
  have hf := (pat_end (.inr ⟨_,he,by simp⟩)).1
  obtain ⟨hi,hf',hs⟩ := series_context (boundary := PatAtomEnd ts)
    (next := fun a x b => a < b ∧ Reads patternStart ts a true a ∧ Reads (doItem (read 1 true)) ts a x b) h
    (by rintro _ _ _ _ rfl hx; refine ⟨by omega,do_lt hx,?_⟩; cases hx with | bind hp => exact pat_starts hp)
    hf.1 (by
      intro _ _ _ hx ha hb _
      refine ⟨do_lt hx,?_⟩
      cases hx with
      | bind hp ho hx hs =>
        have hv := pat_complete hp (.inr ⟨_,ho,by simp⟩)
        have ht := full_read ih hx (by have := hp.covers.1; omega) (expr_end_symbol hs (by decide) (by decide))
        refine ⟨pat_first hp ▸ pat_test,?_⟩
        rw [Reads,doItem,run_bind_ok hv,run_bind_ok (expect_yes ho),run_bind_ok ht,run_bind_ok (expect_yes hs)]
        rfl)
  exact ⟨hi,⟨hf'.1,hf'.2.1⟩,many_complete (by rintro _ _ _ _ rfl h; exact h) hs hf.1.1 (hf.2 ▸ pat_test)⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
