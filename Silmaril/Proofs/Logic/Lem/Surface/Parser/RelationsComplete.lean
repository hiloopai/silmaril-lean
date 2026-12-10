module

public import Silmaril.Logic.Lem.Surface.Parser.Relations.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeGroups
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Relations
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.GroupsComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem functions_read {xs} (h : FunctionsSyntax ts i xs j) (hr : SymbolAt ts j "]") :
    ¬ SymbolAt ts i "check" ∧ Reads functionsP ts i xs j := by
  rcases h with ⟨rfl,rfl⟩ | h
  · exact ⟨excludes hr.choose_spec (by simp),by rw [Reads,functionsP,run_bind_ok (test_yes hr)]; rfl⟩
  have hv := separated_read (p := namedType) h (in_bounds hr.choose_spec) (excludes hr.choose_spec (by simp))
    (fun _ _ _ => typed_field_lt) (by
      rintro _ _ _ hx (he | rfl)
      · exact typed_read hx (.inr ⟨_,he,by simp⟩)
      · exact typed_read hx (.inr ⟨_,hr,by simp⟩))
  obtain ⟨_,_,_,_,hh,_⟩ := h
  cases hh with
  | field hx =>
    have no {op : String} (ho : op ≠ "(") : ¬ SymbolAt ts i op := at_exclude (by
      rcases name_first hx with ⟨_,he⟩ | he <;> simp [he,Ne.symm ho])
    refine ⟨no (by simp),?_⟩
    rw [Reads,functionsP,run_bind_ok (test_no (no (op := "]") (by simp)))]
    exact hv

private theorem check_read {x} (h : CheckSyntax ts i x j) (hf : ¬ SymbolAt ts j "check") :
    Reads checkP ts i x j := by
  cases h with
  | none => rw [Reads,checkP,run_bind_ok (accept_no hf)]; rfl
  | some hc hx he =>
    simp only [Reads,checkP,run_bind_ok (accept_yes hc),↓reduceIte,run_bind_ok (name_complete hx),
      run_bind_ok (expect_yes he)]; rfl

private theorem witness_read {x} (h : WitnessSyntax ts i x j) :
    TypeEnd ts i ∧ ¬ SymbolAt ts i "]" ∧ ∃ k, Reads witnessP ts i x k ∧ SymbolAt ts k ";" ∧ j = k+1 := by
  cases h with
  | none he =>
    refine ⟨.inr ⟨_,he,by simp⟩,excludes he.choose_spec (by simp),_,?_,he,rfl⟩
    rw [Reads,witnessP,run_bind_ok (accept_no (excludes (op := "witness") he.choose_spec (by simp)))]
    rfl
  | some hw ht hx he =>
    refine ⟨.inr ⟨_,hw,by simp⟩,excludes hw.choose_spec (by simp),_,?_,he,rfl⟩
    simp only [Reads,witnessP,run_bind_ok (accept_yes hw),↓reduceIte,run_bind_ok (expect_yes ht),
      run_bind_ok (name_complete hx)]
    rfl

private theorem relation_read {x} (h : RelationSyntax ts i x j) : Reads relation ts i x j := by
  cases h with
  | basic hl hx ha ht he =>
    have hv := scheme_complete ht (.inr ⟨_,he,by simp⟩)
    rw [Reads,relation_eq,run_bind_ok (expect_yes hl),run_bind_ok (name_complete hx),run_bind_ok (expect_yes ha),
      run_bind_ok hv,run_bind_ok (accept_yes he)]
    rfl
  | extended hl hx ha ht hw hc hf he =>
    obtain ⟨hs,hh,_,hwit,hsemi,rfl⟩ := witness_read hw
    obtain ⟨hn,hf⟩ := functions_read hf he
    simp only [Reads,relation_eq,run_bind_ok (expect_yes hl),run_bind_ok (name_complete hx),run_bind_ok (expect_yes ha),
      run_bind_ok (scheme_complete ht hs),run_bind_ok (accept_no hh),Bool.false_eq_true,↓reduceIte,run_bind_ok hwit,
      run_bind_ok (expect_yes hsemi),run_bind_ok (check_read hc hn),run_bind_ok hf,run_bind_ok (expect_yes he)]
    rfl

private theorem ruleBinder_read {b} (h : RuleBinder ts i b j) :
    Reads binderTest ts i true i ∧ Reads ruleBinderP ts i b j := by
  cases h with
  | plain hx =>
    have ht := nameStart_yes hx
    constructor
    · simp only [Reads,binderTest,run_bind_ok ht,run_bind_ok atSym_run,Bool.true_or]; rfl
    · simp only [Reads,ruleBinderP,run_bind_ok ht,↓reduceIte,run_bind_ok (name_complete hx)]; rfl
  | typed hl hx hr =>
    have ht := typed_read hx (.inr ⟨_,hr,by simp⟩)
    cases hx with
    | field hn =>
      have hb := nameStart_paren hl.choose_spec (arg_nonop (starts_named hn).1)
      constructor
      · simp only [Reads,binderTest,run_bind_ok hb,run_bind_ok (test_yes hl)]; rfl
      · simp only [Reads,ruleBinderP,run_bind_ok hb,Bool.false_eq_true,↓reduceIte,run_bind_ok (expect_yes hl),
          run_bind_ok ht,run_bind_ok (expect_yes hr)]; rfl

private theorem rule_read {x} (h : RuleSyntax ts i x j) (hf : ApplicationEnd ts j) : Reads rule ts i x j := by
  cases h with
  | clause hn hc ha hs hd he hg hr hx =>
    rename_i _ k _ _ _ _ _ _ _
    have hv : Reads binderTest ts k false k := by
      have hb := nameStart_no hd.choose_spec (by simp) (by simp)
      have hh := test_no (excludes hd.choose_spec (op := "(") (by simp))
      simp only [Reads,binderTest,run_bind_ok hb,run_bind_ok hh]; rfl
    have ht := many_complete (p := ruleBinderP)
      (by rintro _ _ _ _ rfl hx; exact ⟨ruleBinder_lt hx,ruleBinder_read hx⟩) hs (in_bounds hd.choose_spec) hv
    have hp := expr_complete he (expr_end_symbol hg (by decide) (by decide))
    unfold binderTest ruleBinderP at ht
    simp only [Reads,rule,run_bind_ok (name_complete hn),run_bind_ok (expect_yes hc),run_bind_ok (expect_yes ha),
      run_bind_ok ht,run_bind_ok (expect_yes hd),run_bind_ok hp,run_bind_ok (expect_yes hg),
      run_bind_ok (name_complete hr),run_bind_ok (fieldArgs_complete hx hf)]
    rfl

private theorem relation_first {x} (h : RelationSyntax ts i x j) : SymbolAt ts i "[" := by
  cases h <;> assumption

theorem relation_unique {x y k} (h : RelationSyntax ts i x j) (g : RelationSyntax ts i y k) : x = y ∧ j = k :=
  (relation_read h).unique (relation_read g)

theorem rule_unique {x y k} (h : RuleSyntax ts i x j) (g : RuleSyntax ts i y k)
    (he : ApplicationEnd ts j) (hf : ApplicationEnd ts k) : x = y ∧ j = k :=
  (rule_read h he).unique (rule_read g hf)

end Silmaril.Proofs.Logic.Lem.Surface.Parser
