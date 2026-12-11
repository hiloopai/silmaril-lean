module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.PatternComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.BinderComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem clause_first {r b} (h : ClauseSyntax ts r i b j) : PatFirst (here ts i) := by
  cases h with
  | bind hh =>
    cases hh with
    | function hn => exact name_patFirst hn
    | value hp => exact pat_first hp

private theorem clause_covers {r b} (h : ClauseSyntax ts r i b j) : ∃ s, Covers ts i j s := by
  cases h with
  | bind hh ha _ hx =>
    have hg := ann_le ha
    cases hh with
    | function hn _ hs =>
      exact ⟨_,covers_join hn.covers hx.covers (by have := pats_le hs; omega)⟩
    | value hp _ => exact ⟨_,covers_join hp.covers hx.covers (by omega)⟩

theorem value_covers {v} (h : ValueSyntax ts i v j) : ∃ s, Covers ts i j s := by
  cases h with
  | plain hl ht hx | inline hl _ ht hx | transform hl _ ht hx =>
    exact ⟨_,covers_join (covers_one hl.choose_spec (by simp)) (clause_covers hx).choose_spec
      (by have := targets_le ht; omega)⟩
  | recursive hl _ ht hs =>
    obtain ⟨_,hc⟩ := separated_covers hs (fun _ _ _ => clause_covers)
    exact ⟨_,covers_join (covers_one hl.choose_spec (by simp)) hc (by have := targets_le ht; omega)⟩

private theorem clause_sound {r} : Sound ts (binding r expr) (ClauseSyntax ts r) := fun _ _ _ => binding_expr_sound

private theorem value_sound : Sound ts value (ValueSyntax ts) := by
  intro i v u h
  unfold value at h
  obtain ⟨hl,h⟩ := expectedStep h
  by_cases hr : SymbolAt ts (i+1) "rec"
  · simp only [run_bind_ok (accept_yes hr),↓reduceIte] at h
    obtain ⟨_,_,ht,h⟩ := step (fun _ _ _ => targets_sound) h
    obtain ⟨_,_,hs,h⟩ := step (sepBy_sound clause_sound) h
    cases h
    exact ⟨rfl,.recursive hl hr ht hs⟩
  simp only [run_bind_ok (accept_no hr),Bool.false_eq_true,↓reduceIte,run_bind_ok peek_run] at h
  split at h <;> simp only [run_bind_ok next_run,pure_bind] at h
  all_goals
    obtain ⟨_,_,ht,h⟩ := step (fun _ _ _ => targets_sound) h
    obtain ⟨_,_,hx,h⟩ := step clause_sound h
    cases h
  · exact ⟨rfl,.inline hl (symbol_of_peek ‹_›) ht hx⟩
  · exact ⟨rfl,.transform hl (symbol_of_peek ‹_›) ht hx⟩
  · exact ⟨rfl,.plain hl ht hx⟩

private theorem no_modifier {f} (ht : TargetsSyntax ts i f j) (hx : PatFirst (here ts j)) :
    here ts i ≠ .sym "rec" ∧ here ts i ≠ .sym "inline" ∧ here ts i ≠ .sym "lem_transform" := by
  rcases targets_first ht with rfl | he | he | he
  · refine ⟨?_,?_,?_⟩ <;> intro hh <;> rw [hh] at hx <;> contradiction
  all_goals simp [he]

private theorem value_read {v} (h : ValueSyntax ts i v j) (hf : ExprEnd ts j) (ha : ¬ SymbolAt ts j "and") :
    Reads value ts i v j := by
  cases h with
  | plain hl ht hx =>
    have hh := clause_first hx
    obtain ⟨hr,hi,hm⟩ := no_modifier ht hh
    simp only [Reads,value,run_bind_ok (expect_yes hl),run_bind_ok (accept_no (at_exclude hr)),
      Bool.false_eq_true,↓reduceIte,run_bind_ok peek_run]
    simp only [pure_bind,run_bind_ok (targets_pat ht hh),run_bind_ok ((binding_expr_iff hf).mpr hx)]
    rfl
  | inline hl hm ht hx | transform hl hm ht hx =>
    have hr := excludes (op := "rec") hm.choose_spec (by simp)
    obtain ⟨_,_,hm⟩ := hm
    simp only [Reads,value,run_bind_ok (expect_yes hl),run_bind_ok (accept_no hr),Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hm,Option.getD_some,run_bind_ok next_run,pure_bind,
      run_bind_ok (targets_pat ht (clause_first hx)),run_bind_ok ((binding_expr_iff hf).mpr hx)]
    rfl
  | recursive hl hr ht hs =>
    have hc := separated_read (p := binding true expr) hs (delimited_bound hf.1) ha
      (fun _ _ _ hx => binding_lt hx) (by
        rintro _ _ _ hx (hh | rfl)
        · exact (binding_expr_iff (expr_end_symbol hh (by decide) (by decide))).mpr hx
        · exact (binding_expr_iff hf).mpr hx)
    obtain ⟨_,_,_,_,hx,_⟩ := hs
    simp only [Reads,value,run_bind_ok (expect_yes hl),run_bind_ok (accept_yes hr),↓reduceIte,
      run_bind_ok (targets_pat ht (clause_first hx)),run_bind_ok hc]
    rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
