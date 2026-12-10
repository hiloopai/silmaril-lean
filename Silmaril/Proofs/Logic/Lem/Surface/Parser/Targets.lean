module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.PatternComplete

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem separated_covers {α op r} {xs : List α} (h : Separated ts op r i xs j)
    (hp : ∀ a x b, r a x b → ∃ s, Covers ts a b s) : ∃ s, Covers ts i j s := by
  obtain ⟨_,_,_,_,hh,hseq⟩ := h
  obtain ⟨_,hc⟩ := hp _ _ _ hh
  have extend {i k s xs} (hc : Covers ts i k s) (hs : Series (Separator ts op) r k xs j) :
      ∃ s, Covers ts i j s := by
    clear hseq
    induction hs generalizing s with
    | nil => exact ⟨_,hc⟩
    | cons ha hx _ ih =>
      obtain ⟨_,he⟩ := hp _ _ _ hx
      exact ih (covers_join hc he (by have := ha.2; omega))
  exact extend hc hseq

private theorem separated_read {α op r xs} {p : P α} (h : Separated ts op r i xs j)
    (hj : j < ts.size) (hf : ¬ SymbolAt ts j op)
    (hl : ∀ a x b, r a x b → a < b)
    (hp : ∀ a x b, r a x b → (SymbolAt ts b op ∨ b = j) → Reads p ts a x b) :
    Reads (sepBy1 op p) ts i xs j := by
  obtain ⟨x,ys,k,rfl,hx,hs⟩ := h
  obtain ⟨_,he,hs⟩ := series_context (boundary := fun a => SymbolAt ts a op ∨ a = j)
    (next := fun a x b => a < b ∧ Reads p ts a x b) hs
    (by rintro _ _ _ _ ⟨hh,rfl⟩ hx; exact ⟨by omega,hl _ _ _ hx,.inl hh⟩) (.inr rfl)
    (fun _ _ _ hx _ _ hh => ⟨hl _ _ _ hx,hp _ _ _ hx hh⟩)
  have ht := many_complete (test := accept op) (p := p)
    (by rintro _ _ _ _ ⟨hb,rfl⟩ ⟨hi,hv⟩; exact ⟨by omega,accept_yes hb,hv⟩) hs hj (accept_no hf)
  rw [Reads,sepBy1,someItems,run_bind_ok (hp _ _ _ hx he),run_bind_ok ht]
  rfl

private theorem target_sound : Sound ts target (TargetSyntax ts) := by
  intro i t u h
  rw [target,run_bind_ok current_run] at h
  cases he : ts[i]? with
  | none => rw [he] at h; cases h
  | some v =>
    obtain ⟨k,s,g⟩ := v
    simp only [he,Option.getD_some] at h
    split at h <;> try cases h
    rw [run_bind_ok next_run] at h
    split at h <;> cases h <;> exact ⟨rfl,⟨s,g,he⟩,rfl⟩

private theorem target_complete {x} (h : TargetSyntax ts i x j) : Reads target ts i x j := by
  obtain ⟨⟨_,_,he⟩,rfl⟩ := h
  cases x <;> simp only [Reads,target,run_bind_ok current_run,he,Option.getD_some,targetWord,run_bind_ok next_run] <;> rfl

theorem targets_sound {f} (h : targets.run ⟨ts,i⟩ = .ok (f,u)) :
    u.tokens = ts ∧ TargetsSyntax ts i f u.index := by
  unfold targets at h
  by_cases ht : SymbolAt ts i "non_exec"
  · rw [run_bind_ok (accept_yes ht)] at h; cases h; exact ⟨rfl,.nonExec ht⟩
  simp only [run_bind_ok (accept_no ht),Bool.false_eq_true,↓reduceIte] at h
  by_cases ho : SymbolAt ts i "{"
  · simp only [run_bind_ok (accept_yes ho),↓reduceIte] at h
    by_cases he : SymbolAt ts (i+1) "}"
    · rw [run_bind_ok (accept_yes he)] at h; cases h; exact ⟨rfl,.empty ho he⟩
    simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨_,_,hs,h⟩ := step (sepBy_sound target_sound) h
    obtain ⟨hr,h⟩ := expectedStep h
    cases h
    exact ⟨rfl,.only ho hs hr⟩
  simp only [run_bind_ok (accept_no ho),Bool.false_eq_true,↓reduceIte] at h
  by_cases he : SymbolAt ts i "~{"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨_,_,hs,h⟩ := step (sepBy_sound target_sound) h
    obtain ⟨hr,h⟩ := expectedStep h
    cases h
    exact ⟨rfl,.except he hs hr⟩
  rw [run_bind_ok (accept_no he)] at h; cases h; exact ⟨rfl,.all⟩

private theorem targets_le {t} (h : TargetsSyntax ts i t j) : i ≤ j := by
  cases h <;> try omega
  all_goals
    rename_i hs _
    have := (separated_covers hs (by
      rintro _ _ _ ⟨⟨_,ht⟩,rfl⟩; exact ⟨_,covers_one ht (by simp)⟩)).choose_spec.1
    omega

private theorem target_list {xs} (h : Separated ts ";" (TargetSyntax ts) i xs j) (he : SymbolAt ts j "}") :
    Reads (sepBy1 ";" target) ts i xs j :=
  separated_read h (in_bounds he.choose_spec) (excludes he.choose_spec (by simp))
    (by rintro _ _ _ ⟨_,rfl⟩; omega) (fun _ _ _ hx _ => target_complete hx)

theorem targets_complete {f} (h : TargetsSyntax ts i f j)
    (hne : ¬ SymbolAt ts j "non_exec") (hpos : ¬ SymbolAt ts j "{") (hneg : ¬ SymbolAt ts j "~{") :
    Reads targets ts i f j := by
  cases h with
  | all =>
    simp only [Reads,targets,run_bind_ok (accept_no hne),run_bind_ok (accept_no hpos),
      run_bind_ok (accept_no hneg),Bool.false_eq_true,↓reduceIte]
    rfl
  | nonExec ht => rw [Reads,targets,run_bind_ok (accept_yes ht)]; rfl
  | empty ho he =>
    have hf := excludes ho.choose_spec (op := "non_exec") (by simp)
    simp only [Reads,targets,run_bind_ok (accept_no hf),run_bind_ok (accept_yes ho),run_bind_ok (accept_yes he),
      Bool.false_eq_true,↓reduceIte]
    rfl
  | only ho hs he =>
    have hf := excludes ho.choose_spec (op := "non_exec") (by simp)
    have ht := target_list hs he
    obtain ⟨_,_,_,_,⟨⟨_,hh⟩,_⟩,_⟩ := hs
    have hg := excludes hh (op := "}") (by simp)
    simp only [Reads,targets,run_bind_ok (accept_no hf),run_bind_ok (accept_yes ho),run_bind_ok (accept_no hg),
      Bool.false_eq_true,↓reduceIte,run_bind_ok ht,run_bind_ok (expect_yes he)]
    rfl
  | except ho hs he =>
    have hf := excludes ho.choose_spec (op := "non_exec") (by simp)
    have hg := excludes ho.choose_spec (op := "{") (by simp)
    simp only [Reads,targets,run_bind_ok (accept_no hf),run_bind_ok (accept_no hg),run_bind_ok (accept_yes ho),
      Bool.false_eq_true,↓reduceIte,run_bind_ok (target_list hs he),run_bind_ok (expect_yes he)]
    rfl

private theorem name_patFirst {x} (h : NameSyntax ts i x j) : PatFirst (here ts i) := by
  rcases name_first h with ⟨_,he⟩ | he <;> rw [he] <;> rfl

private theorem targets_pat {f} (h : TargetsSyntax ts i f j) (hx : PatFirst (here ts j)) :
    Reads targets ts i f j := by
  apply targets_complete h <;> intro ho <;> rw [here_at ho.choose_spec] at hx <;> contradiction

private theorem targets_first {f} (h : TargetsSyntax ts i f j) :
    i = j ∨ here ts i = .sym "non_exec" ∨ here ts i = .sym "{" ∨ here ts i = .sym "~{" := by
  cases h with
  | all => exact .inl rfl
  | nonExec ht => exact .inr (.inl (here_at ht.choose_spec))
  | empty ho | only ho => exact .inr (.inr (.inl (here_at ho.choose_spec)))
  | except ho => exact .inr (.inr (.inr (here_at ho.choose_spec)))

end Silmaril.Proofs.Logic.Lem.Surface.Parser
