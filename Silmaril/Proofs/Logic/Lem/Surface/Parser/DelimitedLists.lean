module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Patterns
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Logic.Lem.Surface.Lexer.Defs

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat}


private theorem test_yes {op} (h : SymbolAt ts i op) : Reads (atSym op) ts i true i := by
  simp only [Reads,atSym_run,(sym_test _ _).mpr (here_at h.choose_spec)]

private theorem test_no {op} (h : ¬ SymbolAt ts i op) : Reads (atSym op) ts i false i := by
  have hf : (here ts i == .sym op) = false := Bool.eq_false_iff.mpr
    (fun he => h (symbol_of_peek ((sym_test _ _).mp he)))
  rw [Reads,atSym_run]
  exact congrArg (fun b => Except.ok (b,Cursor.mk ts i)) hf

private theorem comma_items {α r xs} {p : P α}
    (hs : Series (Separator ts ",") r i xs j) (hne : xs ≠ []) (he : SymbolAt ts j ")")
    (progress : ∀ a x b, r a x b → a < b)
    (hp : ∀ a x b, r a x b → i ≤ a → b ≤ j →
      (SymbolAt ts b "," ∨ SymbolAt ts b ")") → Reads p ts a x b) :
    SymbolAt ts i "," ∧ Reads (sepBy1 "," p) ts (i+1) xs j := by
  obtain ⟨_,_,hs⟩ := series_context (boundary := fun a => SymbolAt ts a "," ∨ SymbolAt ts a ")")
    (next := fun a x b => a < b ∧ Reads p ts a x b) hs
    (by rintro _ _ _ _ ⟨hc,rfl⟩ hx; exact ⟨by omega,progress _ _ _ hx,.inl hc⟩)
    (.inr he) (fun _ _ _ hx ha hb hh => ⟨progress _ _ _ hx,hp _ _ _ hx ha hb hh⟩)
  cases hs with
  | nil => contradiction
  | cons hc hx hs =>
    obtain ⟨hc,rfl⟩ := hc
    have ht := many_complete (test := accept ",") (p := p)
      (by rintro _ _ _ _ ⟨he,rfl⟩ ⟨hi,hp⟩; exact ⟨by omega,accept_yes he,hp⟩) hs
      (in_bounds he.choose_spec) (accept_no (excludes he.choose_spec (by simp)))
    refine ⟨hc,?_⟩
    rw [Reads,sepBy1,someItems,run_bind_ok hx.2,run_bind_ok ht]
    rfl

private abbrev semiTest (stop : String) : P Bool := do return (← accept ";") && !(← atSym stop)

private theorem semis_le {α} {r : Nat → α → Nat → Prop} {xs} (hs : Semis ts r i xs j)
    (hp : ∀ a x b, r a x b → a < b) : i ≤ j := by
  induction hs with
  | nil => omega
  | last hx | more hx _ _ _ => have := hp _ _ _ hx; omega

-- A trailing semicolon advances the last negative test by one token.
private theorem semi_items {α stop r xs} {p : P α}
    (hs : Semis ts r i xs j) (hne : xs ≠ []) (he : SymbolAt ts j stop) (hstop : stop ≠ ";")
    (progress : ∀ a x b, r a x b → a < b)
    (hp : ∀ a x b, r a x b → i ≤ a → b ≤ j → (SymbolAt ts b ";" ∨ SymbolAt ts b stop) →
      ¬ SymbolAt ts a stop ∧ Reads p ts a x b) :
    ∃ x ys k, xs = x::ys ∧ i < k ∧ k ≤ j ∧ ¬ SymbolAt ts i stop ∧ r i x k ∧ Reads p ts i x k ∧
      (SymbolAt ts k ";" ∨ SymbolAt ts k stop) ∧ ∀ acc n, j-k < n →
      Reads (manyLoop (semiTest stop) p acc n) ts k (acc.reverse ++ ys) j := by
  induction hs with
  | nil => contradiction
  | last hx =>
    obtain ⟨hf,hx'⟩ := hp _ _ _ hx (by omega) (by omega) (.inr he)
    refine ⟨_,[],_,rfl,progress _ _ _ hx,by omega,hf,hx,hx',.inr he,fun acc n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have hh : ¬ SymbolAt ts _ ";" := excludes he.choose_spec (by simp [hstop])
      simp only [Reads,manyLoop,semiTest,bind_assoc,run_bind_ok (accept_no hh),
        run_bind_ok (test_yes he),pure_bind,List.append_nil]
      rfl
  | @more a b c x xs hx hh ht ih =>
    have hi := progress _ _ _ hx
    have hj := semis_le ht progress
    obtain ⟨hf,hx'⟩ := hp _ _ _ hx (by omega) (by omega) (.inl hh)
    refine ⟨_,_,_,rfl,hi,by omega,hf,hx,hx',.inl hh,fun acc n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      by_cases hz : xs = []
      · subst xs
        cases ht
        simp only [Reads,manyLoop,semiTest,bind_assoc,run_bind_ok (accept_yes hh),
          run_bind_ok (test_yes he),pure_bind,List.append_nil]
        rfl
      · obtain ⟨y,ys,k,rfl,hk,hl,hg,_,hy,_,ih⟩ := ih hz he (fun _ _ _ hx ha => hp _ _ _ hx (by omega))
        simp only [Reads,manyLoop,semiTest,bind_assoc,run_bind_ok (accept_yes hh),
          run_bind_ok (test_no hg),pure_bind,Bool.not_false,Bool.true_and,↓reduceIte,run_bind_ok hy]
        simpa only [Reads,semiTest,List.reverse_cons,List.append_assoc,List.singleton_append] using
          ih (y::acc) n (by omega)

private theorem semis_read {α stop r xs empty} {p : P α}
    (hs : Semis ts r i xs j) (hne : empty = false → xs ≠ []) (he : SymbolAt ts j stop) (hstop : stop ≠ ";")
    (progress : ∀ a x b, r a x b → a < b)
    (hp : ∀ a x b, r a x b → i ≤ a → b ≤ j → (SymbolAt ts b ";" ∨ SymbolAt ts b stop) →
      ¬ SymbolAt ts a stop ∧ Reads p ts a x b) :
    Reads (semiList stop p empty) ts i xs j := by
  by_cases hz : xs = []
  · subst xs
    cases hs
    have : empty = true := by cases empty <;> simp_all
    rw [Reads,semiList,run_bind_ok (test_yes he),this]
    rfl
  obtain ⟨x,ys,k,rfl,_,hl,hf,_,hx,_,hh⟩ := semi_items hs hz he hstop progress hp
  have ht : Reads (semiTail stop p) ts k ys j := hh [] (ts.size-k) (by have := in_bounds he.choose_spec; omega)
  simp only [Reads,semiList,run_bind_ok (test_no hf),Bool.and_false,Bool.false_eq_true,↓reduceIte,
    run_bind_ok hx,run_bind_ok ht]
  rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
