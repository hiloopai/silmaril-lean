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
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Schemes
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private abbrev witnessP : P (Option Name) := do
  if ← accept "witness" then do
    expect "type"
    pure (some (← name))
  else pure none

private abbrev checkP : P (Option Name) := do
  if ← accept "check" then do
    let x ← name
    expect ";"
    pure (some x)
  else pure none

private abbrev functionsP := do if ← atSym "]" then pure [] else sepBy1 ";" namedType

private theorem bind_choice {α β} {c : Prop} [Decidable c] (a b : P α) (f : α → P β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl

private theorem relation_eq : relation = (do
    expect "["
    let x ← name
    expect ":"
    let t ← scheme
    if ← accept "]" then return ⟨x,t,none,none,[]⟩
    let w ← witnessP
    expect ";"
    let c ← checkP
    let fs ← functionsP
    expect "]"
    return ⟨x,t,w,c,fs⟩) := by
  simp only [relation,witnessP,checkP,functionsP,bind_assoc,bind_choice]

private theorem witness_sound : Sound ts witnessP
    (fun i x j => SymbolAt ts j ";" → WitnessSyntax ts i x (j+1)) := by
  intro i x u h
  by_cases he : SymbolAt ts i "witness"
  · simp only [witnessP,run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨ht,h⟩ := expectedStep h
    obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
    cases h; exact ⟨rfl,.some he ht hx⟩
  · rw [witnessP,run_bind_ok (accept_no he)] at h
    cases h; exact ⟨rfl,.none⟩

private theorem check_sound : Sound ts checkP (CheckSyntax ts) := by
  intro i x u h
  by_cases he : SymbolAt ts i "check"
  · simp only [checkP,run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
    obtain ⟨ht,h⟩ := expectedStep h
    cases h; exact ⟨rfl,.some he hx ht⟩
  · rw [checkP,run_bind_ok (accept_no he)] at h
    cases h; exact ⟨rfl,.none⟩

private theorem functions_sound : Sound ts functionsP (FunctionsSyntax ts) := by
  intro i x u h
  rw [functionsP,run_bind_ok atSym_run] at h
  split at h
  · cases h; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨he,hg⟩ := sepBy_sound typed_field _ _ _ h
    exact ⟨he,.inr hg⟩

private theorem relation_sound : Sound ts relation (RelationSyntax ts) := by
  intro i x u h
  rw [relation_eq] at h
  obtain ⟨hl,h⟩ := expectedStep h
  obtain ⟨_,_,hn,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨hc,h⟩ := expectedStep h
  obtain ⟨_,k,ht,h⟩ := step (fun _ _ _ => scheme_sound) h
  by_cases hr : SymbolAt ts k "]"
  · rw [run_bind_ok (accept_yes hr)] at h
    cases h; exact ⟨rfl,.basic hl hn hc ht hr⟩
  simp only [run_bind_ok (accept_no hr),Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,_,hw,h⟩ := step witness_sound h
  obtain ⟨hs,h⟩ := expectedStep h
  obtain ⟨_,_,hk,h⟩ := step check_sound h
  obtain ⟨_,_,hf,h⟩ := step functions_sound h
  obtain ⟨he,h⟩ := expectedStep h
  cases h; exact ⟨rfl,.extended hl hn hc ht (hw hs) hk hf he⟩

private abbrev ruleBinderP : P (Name × Option Ty) := do
  if ← nameStart then return (← name,none)
  expect "("
  let (x,t) ← namedType
  expect ")"
  return (x,some t)

private theorem ruleBinder_sound : Sound ts ruleBinderP (RuleBinder ts) := by
  intro i x u h
  obtain ⟨b,hb,_⟩ := nameStart_run ts i
  rw [ruleBinderP,run_bind_ok hb] at h
  cases b
  · obtain ⟨hl,h⟩ := expectedStep h
    obtain ⟨⟨_,_⟩,_,hf,h⟩ := step typed_field h
    obtain ⟨hr,h⟩ := expectedStep h
    cases h; exact ⟨rfl,.typed hl hf hr⟩
  · obtain ⟨_,_,hn,h⟩ := step (fun _ _ _ => name_sound) h
    cases h; exact ⟨rfl,.plain hn⟩

private theorem rule_sound : Sound ts rule (RuleSyntax ts) := by
  intro i x u h
  obtain ⟨_,_,hn,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨hc,h⟩ := expectedStep h
  obtain ⟨ha,h⟩ := expectedStep h
  have hb : Sound ts (many binderTest ruleBinderP) (Series Eq (RuleBinder ts)) := by
    intro i xs u h
    obtain ⟨he,hs,_⟩ := many_test (test := binderTest) (ts := ts) (by
      intro i; obtain ⟨b,hb,_⟩ := nameStart_run ts i
      unfold Reads binderTest; rw [run_bind_ok hb,run_bind_ok atSym_run]; exact ⟨_,rfl⟩) ruleBinder_sound _ _ _ h
    exact ⟨he,hs⟩
  obtain ⟨_,_,hs,h⟩ := step hb h
  obtain ⟨hd,h⟩ := expectedStep h
  obtain ⟨_,_,he,h⟩ := step (r := Full ts) (fun _ _ _ h => ⟨(expr_sound h).1,(expr_sound h).2.1⟩) h
  obtain ⟨hg,h⟩ := expectedStep h
  obtain ⟨_,_,hr,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => fieldArgs_sound) h
  cases h; exact ⟨rfl,.clause hn hc ha hs hd he hg hr hx⟩

private theorem typed_covers {x} (h : TypedField ts i x j) : ∃ s, Covers ts i j s := by
  cases h with | field hx _ ht => exact ⟨_,covers_join hx.covers ht.covers (by omega)⟩

theorem relation_covers {x} (h : RelationSyntax ts i x j) : ∃ s, Covers ts i j s := by
  cases h with
  | basic hl hx _ ht hr =>
    exact ⟨_,bracket hl.choose_spec hr.choose_spec (by have := hx.covers.1; have := ht.covers.choose_spec.1; omega)⟩
  | extended hl hx _ ht hw hc hf hr =>
    have witness {i j x} (h : WitnessSyntax ts i x j) : i < j := by
      cases h with
      | none => omega
      | some _ _ h => have := h.covers.1; omega
    have check {i j x} (h : CheckSyntax ts i x j) : i ≤ j := by
      cases h with
      | none => omega
      | some _ h => have := h.covers.1; omega
    have := hx.covers.1; have := ht.covers.choose_spec.1; have := witness hw; have := check hc
    refine ⟨_,bracket hl.choose_spec hr.choose_spec ?_⟩
    rcases hf with ⟨_,hh⟩ | hf
    · omega
    · have := (separated_covers hf (fun _ _ _ => typed_covers)).choose_spec.1; omega

private theorem ruleBinder_lt {b} (h : RuleBinder ts i b j) : i < j := by
  cases h with
  | plain hx => exact hx.covers.1
  | typed _ ht => have := typed_field_lt ht; omega

private theorem args_cover {s xs k} (hc : Covers ts i j s) (hs : Series Eq (ExprSyntax ts .field) j xs k) :
    ∃ r, Covers ts i k r := by
  induction hs generalizing s with
  | nil => exact ⟨_,hc⟩
  | cons he hx _ ih => cases he; exact ih (covers_join hc hx.covers (by omega))

theorem rule_covers {x} (h : RuleSyntax ts i x j) : ∃ s, Covers ts i j s := by
  cases h with
  | clause hn _ _ hs _ he _ hr hx =>
    have := series_le hs (fun _ _ => Nat.le_of_eq) (fun _ _ _ hx => Nat.le_of_lt (ruleBinder_lt hx))
    exact args_cover (covers_join hn.covers hr.covers (by have := he.covers.1; omega)) hx

end Silmaril.Proofs.Logic.Lem.Surface.Parser
