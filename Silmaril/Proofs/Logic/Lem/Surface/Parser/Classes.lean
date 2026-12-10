module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Modules
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Values
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeGroups
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.GroupsComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Schemes
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SchemesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.PatternComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem backend_read {x} (h : BackendSyntax ts i x j) : Reads backend ts i x j := by
  obtain ⟨⟨_,_,ht⟩,rfl⟩ := h
  simp only [Reads,backend,run_bind_ok peek_run,ht,Option.getD_some,run_bind_ok next_run]; rfl

private theorem spec_read {x a k} (hn : NameSyntax ts i x j) (ha : AsciiSyntax ts j a k)
    (hc : SymbolAt ts k ":") : Reads specName ts i (x,a) (k+1) := by
  rw [Reads,specName,run_bind_ok (name_complete hn)]
  cases ha with
  | none =>
    have hv := excludes (op := "[") hc.choose_spec (by simp)
    simp only [run_bind_ok (accept_no hv),Bool.false_eq_true,↓reduceIte,pure_bind,run_bind_ok (expect_yes hc)]
    rfl
  | some hl hx hr =>
    have hv := backend_read ⟨⟨_,hx⟩,rfl⟩
    simp only [run_bind_ok (accept_yes hl),↓reduceIte,run_bind_ok hv,run_bind_ok (expect_yes hr),
      pure_bind,run_bind_ok (expect_yes hc)]
    rfl

private abbrev methodP : P Method := do
  expect "val"
  let f ← targets
  let (x,a) ← specName
  return ⟨f,x,a,← ty⟩

private theorem method_sound : Sound ts methodP (MethodSyntax ts) := by
  intro i m u h
  obtain ⟨hv,h⟩ := expectedStep h
  obtain ⟨_,_,hf,h⟩ := step (fun _ _ _ => targets_sound) h
  obtain ⟨⟨x,a⟩,⟨tt,k⟩,hx,h⟩ := bind_inv h
  obtain ⟨he,_,l,hname,ha,hc,hl⟩ := specName_sound hx
  change tt = ts at he
  change k = l+1 at hl
  subst tt k
  obtain ⟨_,_,ht,h⟩ := step tyStep h
  cases h; exact ⟨rfl,.method hv hf hname ha hc ht⟩

private theorem method_lt {m} (h : MethodSyntax ts i m j) : i < j := by
  cases h with
  | method _ hf hx ha _ ht =>
    have := targets_le hf; have := hx.covers.1; have := ascii_le ha; have := ht.covers.1; omega

private theorem inst_arg_first {t} (h : InstanceArgSyntax ts i t j) :
    i < j ∧ AtomEnd ts i := by
  cases h with
  | ty ht =>
    obtain ⟨_,_,_,_,_,ha,_⟩ := ht.covers
    exact ⟨ht.covers.1,in_bounds ha,
      at_exclude (arg_excludes ht rfl)⟩
  | length ht =>
    obtain ⟨_,_,_,_,ha,_⟩ := ht.endpoints
    exact ⟨ht.progress,in_bounds ha,at_exclude (by
      intro e; have := (length_first ht).1; rw [e] at this; contradiction)⟩

theorem classBlock_covers {d} (h : ClassBlock ts i d j) : ∃ s, Covers ts i j s := by
  cases h with
  | cls ht hb _ hx hp _ _ hs he =>
    have := series_le hs (fun _ _ => Nat.le_of_eq) (fun _ _ _ h => Nat.le_of_lt (method_lt h))
    have := hx.covers.1
    have := param_lt hp
    exact ⟨_,bracket ht.choose_spec he.choose_spec (by cases hb <;> omega)⟩
  | inst ht hq _ hc ha _ _ hs he =>
    have := series_le hs (fun _ _ => Nat.le_of_eq) (fun _ _ _ h => Nat.le_of_lt (value_covers h).choose_spec.1)
    have := hc.covers.choose_spec.1
    have := (inst_arg_first ha).1
    refine ⟨_,bracket ht.choose_spec he.choose_spec ?_⟩
    rcases quant_cover hq with e | ⟨_,hv⟩
    · omega
    · have := hv.1; omega

private theorem body_series {α op r} {p : P α} (hp : Sound ts p r) :
    Sound ts (someItems (atSym op) p) (fun i xs j => xs ≠ [] ∧ Series Eq r i xs j) :=
  fun _ _ _ h => some_series (fun _ => ⟨_,rfl⟩) hp h

private theorem classBlock_sound {d} (hc : SymbolAt ts i "class")
    (h : classDef.run ⟨ts,i+1⟩ = .ok (d,u)) : u.tokens = ts ∧ ClassBlock ts i d u.index := by
  have hb : Sound ts (accept "inline") (InlineSyntax ts) := by
    intro i b u h
    by_cases he : SymbolAt ts i "inline"
    · rw [accept_yes he] at h; cases h; exact ⟨rfl,.inline he⟩
    · rw [accept_no he] at h; cases h; exact ⟨rfl,.plain⟩
  obtain ⟨_,_,hi,h⟩ := step hb h
  obtain ⟨hl,h⟩ := expectedStep h
  obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨_,_,hp,h⟩ := step param_sound h
  obtain ⟨hr,h⟩ := expectedStep h
  obtain ⟨_,_,⟨hn,hs⟩,h⟩ := step (body_series method_sound) h
  obtain ⟨he,h⟩ := expectedStep h
  cases h; exact ⟨rfl,.cls hc hi hl hx hp hr hn hs he⟩

private theorem inst_sound {d b} (hc : SymbolAt ts i (instanceWord b))
    (h : (instanceDef b).run ⟨ts,i+1⟩ = .ok (d,u)) : u.tokens = ts ∧ ClassBlock ts i d u.index := by
  obtain ⟨_,_,hq,h⟩ := step (fun _ _ _ => quant_sound) h
  obtain ⟨hl,h⟩ := expectedStep h
  obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => path_sound) h
  obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => instanceArg_sound) h
  obtain ⟨hr,h⟩ := expectedStep h
  obtain ⟨_,_,⟨hn,hs⟩,h⟩ := step (body_series value_sound) h
  obtain ⟨he,h⟩ := expectedStep h
  cases h; exact ⟨rfl,.inst hc hq hl hx hp hr hn hs he⟩

private theorem method_read {m} (h : MethodSyntax ts i m j) (hf : TypeEnd ts j) : Reads methodP ts i m j := by
  cases h with
  | method hv ht hx ha hc hy =>
    simp only [Reads,methodP,run_bind_ok (expect_yes hv),run_bind_ok (targets_pat ht (name_patFirst hx)),
      run_bind_ok (spec_read hx ha hc),run_bind_ok (ty_complete hy hf)]
    rfl

-- Each member stops at the next member's keyword or the matching end.
private theorem read_members {α op r xs} {p : P α} (h : Series Eq r i xs j) (hne : xs ≠ [])
    (he : SymbolAt ts j "end") (ho : op ≠ "end")
    (first : ∀ a x b, r a x b → a < b ∧ SymbolAt ts a op)
    (read : ∀ a x b, r a x b → (SymbolAt ts b op ∨ SymbolAt ts b "end") → Reads p ts a x b) :
    Reads (someItems (atSym op) p) ts i xs j := by
  obtain ⟨_,_,hs⟩ := series_context (boundary := fun a => SymbolAt ts a op ∨ SymbolAt ts a "end")
    (next := fun a x b => a < b ∧ Reads (atSym op) ts a true a ∧ Reads p ts a x b) h
    (by rintro _ _ _ _ rfl hx; exact ⟨by omega,(first _ _ _ hx).1,.inl (first _ _ _ hx).2⟩) (.inr he)
    (fun _ _ _ hx _ _ hf => ⟨(first _ _ _ hx).1,test_yes (first _ _ _ hx).2,read _ _ _ hx hf⟩)
  cases hs with
  | nil => contradiction
  | cons ha hx hs =>
    cases ha
    have hf := test_no (op := op) (excludes he.choose_spec (by simp [Ne.symm ho]))
    have hv := many_complete (p := p) (by rintro _ _ _ _ rfl hh; exact hh) hs (in_bounds he.choose_spec) hf
    rw [Reads,someItems,run_bind_ok hx.2.2,run_bind_ok hv]
    rfl

private theorem inline_read {b} (h : InlineSyntax ts i b j) (hf : SymbolAt ts j "(") :
    Reads (accept "inline") ts i b j := by
  cases h with
  | plain => exact accept_no (excludes hf.choose_spec (by simp))
  | inline h => exact accept_yes h

private theorem classBlock_read {p s d} (h : ClassBlock ts i d j) (hc : Covers ts i j s) :
    Reads (declaration p) ts i ⟨s,d⟩ j := by
  simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hc,run_bind_ok peek_run]
  cases h with
  | cls ht hi hl hx hp hr hn hs he =>
    have hv := read_members (p := methodP) (op := "val") hs hn he (by simp)
      (fun _ _ _ h => ⟨method_lt h,by cases h; assumption⟩)
      (by rintro _ _ _ h (hf|hf) <;> exact method_read h (.inr ⟨_,hf,by simp⟩))
    obtain ⟨_,_,ht⟩ := ht
    simp only [bind_assoc,
      ht,Option.getD_some,run_bind_ok next_run,classDef,run_bind_ok (inline_read hi hl),
      run_bind_ok (expect_yes hl),run_bind_ok (name_complete hx),run_bind_ok (param_read hp),
      run_bind_ok (expect_yes hr)]
    unfold methodP at hv
    simp only [run_bind_ok hv,run_bind_ok (expect_yes he),pure_bind,finish_cover hc]
  | inst ht hq hl hx ha hr hn hs he =>
    have hv := read_members (p := value) (op := "let") hs hn he (by simp)
      (fun _ _ _ h => ⟨(value_covers h).choose_spec.1,by cases h <;> assumption⟩)
      (by rintro _ _ _ h (hf|hf) <;> exact value_read h (expr_end_symbol hf (by decide) (by decide))
            (excludes hf.choose_spec (by simp)))
    have hx' := path_complete hx (inst_arg_first ha).2.1 (inst_arg_first ha).2.2
    have hq' := instance_quant hq hl hx
    obtain ⟨_,_,ht⟩ := ht
    cases ‹Bool› <;>
      simp only [bind_assoc,
        ht,Option.getD_some,instanceWord,Bool.false_eq_true,↓reduceIte,run_bind_ok next_run,instanceDef,
        run_bind_ok hq',run_bind_ok (expect_yes hl),run_bind_ok hx',run_bind_ok (instanceArg_complete ha hr),
        run_bind_ok (expect_yes hr),run_bind_ok hv,run_bind_ok (expect_yes he),pure_bind,finish_cover hc]

end Silmaril.Proofs.Logic.Lem.Surface.Parser
