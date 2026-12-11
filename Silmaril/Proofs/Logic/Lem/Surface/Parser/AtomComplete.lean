module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.BinderComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.CollectionComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem atom_read {read n x} (ih : NestedExpr ts read n) (h : ExprSyntax ts .atom i x j)
    (hn : j-i ≤ n+1) (hj : j < ts.size) : Reads (atomExpr read) ts i x j := by
  cases h with
  | ident hp hc hf =>
    have hb := nameStart_yes hp.choose_spec.1
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,↓reduceIte,
      run_bind_ok (path_complete hp hj hf),pure_bind,current_start hc,finish_cover hc]
  | literal ht | nvar ht | backend ht =>
    have hb := nameStart_no ht (by simp) (by simp)
    obtain ⟨_,he⟩ := ht
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,he,Option.getD_some,run_bind_ok next_run,pure_bind,finish_run _ _ he]
  | unit hl hr =>
    have hb := nameStart_paren hl (by rw [here_at hr]; rintro _ h; cases h; decide)
    obtain ⟨g,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok (accept_yes ⟨_,b,hr⟩),
      pure_bind,finish_run _ _ hr]
  | paren hl hx hr | typed hl hx _ _ hr | tuple hl hx _ _ hr =>
    have hb := nameStart_paren hl (first_nonop ((expr_first hx).imp_right And.right))
    have hi := hx.covers.1
    obtain ⟨g,hl⟩ := hl
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,
      run_bind_ok (accept_no (expr_excludes (op := ")") hx rfl rfl)),pure_bind]
    first
    | have hv := full_read ih hx (by omega) (expr_end_symbol ⟨_,hr⟩ (by decide) (by decide))
      obtain ⟨b,hr⟩ := hr
      simp only [run_bind_ok hv,run_bind_ok peek_run,hr,Option.getD_some]
      split <;> try (rename_i he; simp at he)
      simp only [bind_assoc,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
    | rename_i ha ht
      have he := ht.covers.1
      have hv := full_read ih hx (by omega) (expr_end_symbol ha (by decide) (by decide))
      have hy := ty_complete ht (.inr ⟨")",⟨_,hr⟩,by simp⟩)
      obtain ⟨_,_,ha⟩ := ha
      obtain ⟨b,hr⟩ := hr
      simp only [run_bind_ok hv,run_bind_ok peek_run,ha,Option.getD_some,bind_assoc,run_bind_ok next_run,
        run_bind_ok hy,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
    | rename_i hne hs
      obtain ⟨hc,ht⟩ := comma_items (p := read 1 true) hs hne ⟨_,hr⟩ (fun _ _ _ hx => hx.covers.1)
        (by intro _ _ _ hx hi' hj' h; apply full_read ih hx (by omega)
            rcases h with h | h <;> exact expr_end_symbol h (by decide) (by decide))
      have hle := series_le hs (by rintro _ _ ⟨_,rfl⟩; omega) (fun _ _ _ h => Nat.le_of_lt h.covers.1)
      have hv := full_read ih hx (by omega) (expr_end_symbol hc (by decide) (by decide))
      obtain ⟨_,_,hc⟩ := hc
      obtain ⟨b,hr⟩ := hr
      simp only [run_bind_ok hv,run_bind_ok peek_run,hc,Option.getD_some,bind_assoc,run_bind_ok next_run,
        run_bind_ok ht,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | block hl hx hr =>
    have hv := full_read ih hx (by omega) (expr_end_symbol ⟨_,hr⟩ (by decide) (by decide))
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨g,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,
      run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | vector hl hs hr =>
    have ht := semis_read (p := read 1 true) (empty := true) hs (by simp) ⟨_,hr⟩ (by simp)
      (fun _ _ _ hx => hx.covers.1) (by
        intro _ _ _ hx ha hb h
        refine ⟨expr_excludes hx rfl rfl,full_read ih hx (by omega) ?_⟩
        rcases h with h | h <;> exact expr_end_symbol h (by decide) (by decide))
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok ht,pure_bind,
      run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | @collection l _ _ _ _ _ hl hs hr =>
    have hv := coll_read (l := l) ih hs ⟨_,hr⟩ (by omega)
    have hb := nameStart_no hl (by simp) (by cases l <;> simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    cases l <;> simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | @comp l _ _ _ _ _ _ _ _ _ hl hx hb hq hne hs hb' hy hr =>
    have hv := comp_read (l := l) ih hx hb hq hne hs hb' hy ⟨_,hr⟩ (by omega)
    have hb := nameStart_no hl (by simp) (by cases l <;> simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    cases l <;> simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | setComp hl hx hb hy hr =>
    have hv := set_read ih hx hb hy ⟨_,hr⟩ (by omega)
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | record hl hne hs hr =>
    have hv := record_read ih hs hne ⟨_,hr⟩ (by omega)
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | update hl hx hw hne hs hr =>
    have hv := update_read ih hx hw hs hne ⟨_,hr⟩ (by omega)
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | cases hl hx hw hs hr =>
    have := hx.covers.1
    have := branches_le hs
    have he := full_read ih hx (by omega) (expr_end_symbol hw (by decide) (by decide))
    have hv := arms_read ih hs (by omega) ⟨_,hr⟩
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok he,
      run_bind_ok (expect_yes hw),run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | function hl hs hr =>
    have hv := arms_read ih hs (by omega) ⟨_,hr⟩
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_run _ _ hr]
  | doBlock hl hm hs hi hx hr =>
    have := hm.covers.choose_spec.1
    have := hx.covers.1
    obtain ⟨hh,⟨hk,hf⟩,ht⟩ := do_read ih hs (by omega) hi
    have hp := path_complete hm hk hf
    have hv := full_read ih hx (by omega) (expr_end_symbol ⟨_,hr⟩ (by decide) (by decide))
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,atomExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hp,
      run_bind_ok ht,run_bind_ok (expect_yes hi),run_bind_ok hv,run_bind_ok (expect_yes ⟨_,b,hr⟩),pure_bind,finish_run _ _ hr]

end Silmaril.Proofs.Logic.Lem.Surface.Parser
