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
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem pattern_covers {lev p} (h : PatternSyntax ts lev i p j) : Covers ts i j p.span := by
  induction h using PatternSyntax.rec (motive_2 := fun i _ j _ => i ≤ j)
    (motive_3 := fun i _ j _ => i ≤ j) (motive_4 := fun i _ j _ => i ≤ j)
    (motive_5 := fun i _ j _ => i ≤ j) (motive_6 := fun i _ j _ => i ≤ j)
    (motive_7 := fun i _ j _ => i ≤ j) with
  | wild ht | lit ht => exact covers_one ht (by simp)
  | id _ hc | apply _ _ hc _ => exact hc
  | simple _ ih | pat _ ih => exact ih
  | unit hl hr => exact bracket hl hr (by omega)
  | add hx _ hr _ => exact covers_join hx.covers (covers_one hr (by simp)) (by omega)
  | paren hl _ hr ih | tuple hl _ _ _ hr ih _ => exact bracket hl hr (by have := ih.1; omega)
  | alias hl _ _ hx hr ih | typed hl _ _ hx hr ih =>
    exact bracket hl hr (by have := ih.1; have := hx.covers.1; omega)
  | list hl _ hr _ | record hl _ _ hr _ | vector hl _ _ hr _ | concat hl _ _ hr _ =>
    exact bracket hl hr (by omega)
  | cons _ _ _ a b => exact covers_join a b (by omega)
  | field hp _ _ ih => have := hp.covers.choose_spec.1; have := ih.1; omega
  | _ =>
    first
    | omega
    | have := (show Covers _ _ _ _ from by assumption).1; omega
    | have := (show Covers _ _ _ _ from by assumption).1
      have := (show Separator _ _ _ _ from by assumption).2
      omega

private theorem decimalStep : Sound ts decimal (fun i n j =>
    ∃ text s, At ts i (.literal (.num text n)) s ∧ text.toList.all Char.isDigit = true ∧ j = i+1) := by
  intro i n u h
  rw [decimal, run_bind_ok peek_run] at h
  cases he : ts[i]? with
  | none => rw [he] at h; cases h
  | some v =>
    obtain ⟨k,s,g⟩ := v
    simp only [he, Option.getD_some] at h
    split at h <;> try cases h
    split at h <;> cases h
    exact ⟨rfl,_,s,⟨g,he⟩,by assumption,rfl⟩

private theorem path_single {p} (h : PathSyntax ts i p j) (he : p.rest = []) :
    NameSyntax ts i p.root j := by
  obtain ⟨k,hp,hs⟩ := h
  rw [he] at hs
  cases hs
  exact hp

private theorem patternStart_run (ts : Array Token) (i : Nat) :
    ∃ b, Reads patternStart ts i b i := by
  simp only [Reads, patternStart, run_bind_ok peek_run]
  exact ⟨_,rfl⟩

private theorem patternAtom_sound {nested atom : P Pattern}
    (hn : Sound ts nested (PatternSyntax ts .pat)) (ha : Sound ts atom (PatternSyntax ts .atom)) :
    Sound ts (patternAtom nested atom) (PatternSyntax ts .atom) := by
  intro i p u h
  obtain ⟨b,hb,_⟩ := nameStart_run ts i
  simp only [patternAtom, located, bind_assoc, run_bind_ok current_run, run_bind_ok hb] at h
  cases b with
  | true =>
    simp only [↓reduceIte, bind_assoc] at h
    obtain ⟨id,j,hid,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨r,hc⟩ := hid.covers
    rw [current_start hc, run_bind_ok atSym_run] at h
    split at h
    · rename_i ht
      simp only [Bool.and_eq_true, List.isEmpty_iff, sym_test] at ht
      have hs := symbol_of_peek ht.2
      simp only [bind_assoc, pure_bind, run_bind_ok next_run] at h
      obtain ⟨n,k,⟨_,_,⟨g,he⟩,hd,rfl⟩,h⟩ := step decimalStep h
      rw [finish_run _ _ he] at h
      cases h
      exact ⟨rfl,.add (path_single hid ht.1) hs ⟨g,he⟩ hd⟩
    · simp only [pure_bind, finish_cover hc] at h
      cases h
      exact ⟨rfl,.id hid hc⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, run_bind_ok peek_run] at h
    cases he : ts[i]? with
    | none => rw [he] at h; cases h
    | some v =>
      obtain ⟨k,s,g⟩ := v
      simp only [he, Option.getD_some] at h
      split at h <;> try (simp only [bind_assoc, pure_bind, run_bind_ok next_run] at h)
      · rw [finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.wild ⟨g,he⟩⟩
      · rw [finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.lit ⟨g,he⟩⟩
      · by_cases hc : SymbolAt ts (i+1) ")"
        · obtain ⟨r,b,hr⟩ := hc
          simp only [run_bind_ok (accept_yes ⟨r,b,hr⟩), ↓reduceIte, pure_bind, finish_run _ _ hr] at h
          cases h
          exact ⟨rfl,.unit ⟨g,he⟩ ⟨b,hr⟩⟩
        simp only [run_bind_ok (accept_no hc), Bool.false_eq_true, ↓reduceIte, bind_assoc] at h
        obtain ⟨x,j,hx,h⟩ := step hn h
        rw [run_bind_ok peek_run] at h
        split at h <;> simp only [bind_assoc, pure_bind, run_bind_ok next_run] at h
        · rename_i hal
          obtain ⟨y,k,hy,h⟩ := step (fun _ _ _ => name_sound) h
          obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.alias ⟨g,he⟩ hx (symbol_of_peek hal) hy hr⟩
        · rename_i ht
          obtain ⟨y,k,hy,h⟩ := step tyStep h
          obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.typed ⟨g,he⟩ hx (symbol_of_peek ht) hy hr⟩
        · rename_i ht
          obtain ⟨ys,k,⟨_,_,_,rfl,hy,hys⟩,h⟩ := step (sepBy_sound hn) h
          obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.tuple ⟨g,he⟩ hx (by simp) (.cons ⟨symbol_of_peek ht,rfl⟩ hy hys) hr⟩
        · obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.paren ⟨g,he⟩ hx hr⟩
      · obtain ⟨xs,j,⟨hne,hxs⟩,h⟩ := step (semiList_sound (assignment_sound hn)) h
        obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.record ⟨g,he⟩ (hne rfl) hxs hr⟩
      · obtain ⟨xs,j,⟨_,hxs⟩,h⟩ := step (semiList_sound hn) h
        obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.list ⟨g,he⟩ hxs hr⟩
      · obtain ⟨x,j,hx,h⟩ := step ha h
        obtain ⟨b,hb⟩ := patternStart_run ts j
        rw [run_bind_ok hb] at h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at h
        · obtain ⟨xs,⟨tt,k⟩,hh,h⟩ := bind_inv h
          obtain ⟨heq,hs⟩ := semiTail_sound ha hx hh
          change tt = ts at heq
          subst tt
          obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.vector ⟨g,he⟩ (by simp) hs hr⟩
        · obtain ⟨xs,k,⟨hs,hne⟩,h⟩ := step (many_test (patternStart_run ts) ha) h
          have hlen : xs ≠ [] := by intro e; have h := hne e; unfold Reads at h; rw [hb] at h; cases h
          obtain ⟨r,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.concat ⟨g,he⟩ (by have := List.length_pos_iff.mpr hlen; simp; omega)
            (.cons rfl hx hs) hr⟩
      · cases h

private theorem patternApp_sound {atom : P Pattern} (ha : Sound ts atom (PatternSyntax ts .atom)) :
    Sound ts (patternApp atom) (PatternSyntax ts .app) := by
  intro i p u h
  unfold patternApp at h
  obtain ⟨x,j,hx,h⟩ := step ha h
  split at h
  · rename_i id he
    obtain ⟨xs,k,⟨hs,_⟩,h⟩ := step (many_test (patternStart_run ts) ha) h
    obtain ⟨r,hr⟩ := covers_extend (pattern_covers hx) hs
      (fun _ _ e => Nat.le_of_eq e) (fun _ _ _ => pattern_covers)
    rw [finish_cover hr] at h
    cases h
    cases hx <;> cases he
    exact ⟨rfl,.apply ‹_› hs hr⟩
  · cases h
    exact ⟨rfl,.simple hx⟩

private theorem cons_syntax {p}
    (h : RightChain ts (PatternSyntax ts .app) "::" PatternNode.cons i p j) :
    PatternSyntax ts .pat i p j := by
  induction h with
  | one hx => exact .pat hx
  | more hx hop _ ih => exact .cons hx hop ih

private theorem pattern_sound (n : Nat) :
    Sound ts (patternP n true) (PatternSyntax ts .atom) ∧
    Sound ts (patternP n false) (fun i p j => PatternSyntax ts .pat i p j ∧ ¬ SymbolAt ts j "::") := by
  induction n with
  | zero => constructor <;> intro _ _ _ h <;> rw [patternP] at h <;> cases h
  | succ n ih =>
    have atom := patternAtom_sound (nested := patternP n false)
      (fun _ _ _ h => ⟨(ih.2 _ _ _ h).1,(ih.2 _ _ _ h).2.1⟩) ih.1
    refine ⟨atom, fun _ _ _ h => ?_⟩
    obtain ⟨he,hs,hf⟩ := chainRight_sound (patternApp_sound atom) h
    exact ⟨he,cons_syntax hs,hf⟩

theorem pat_sound {p} (h : pat.run ⟨ts,i⟩ = .ok (p,u)) :
    u.tokens = ts ∧ PatternSyntax ts .pat i p u.index ∧ ¬ SymbolAt ts u.index "::" :=
  (pattern_sound (ts.size-i)).2 _ _ _ h

theorem atomicPats_sound {ps} (h : atomicPats.run ⟨ts,i⟩ = .ok (ps,u)) :
    u.tokens = ts ∧ ps ≠ [] ∧ Series Eq (PatternSyntax ts .atom) i ps u.index :=
  some_series (patternStart_run ts) (pattern_sound (ts.size-i)).1 h

private theorem annotated : Sound ts annotation (AnnotationSyntax ts) := by
  intro i x u h
  unfold annotation at h
  by_cases ht : SymbolAt ts i ":"
  · simp only [run_bind_ok (accept_yes ht), ↓reduceIte] at h
    obtain ⟨y,k,hy,h⟩ := step tyStep h
    cases h
    exact ⟨rfl,.some ht hy⟩
  · rw [run_bind_ok (accept_no ht)] at h
    cases h
    exact ⟨rfl,.none⟩

private theorem bare_function {p f x xs} (h : PatternSyntax ts .pat i p j)
    (he : p.val = .app ⟨f,[]⟩ (x::xs)) : HeadSyntax ts false i (.function f (x::xs)) j := by
  cases h with
  | cons => cases he
  | pat ha =>
    cases ha with
    | simple hx => cases hx <;> cases he
    | apply hp hs _ =>
      cases he
      exact .function (path_single hp rfl) (by simp) hs

theorem binding_sound {recFlag rhs r b}
    (hp : ∀ i x u, rhs.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ r i x u.index)
    (h : (binding recFlag rhs).run ⟨ts,i⟩ = .ok (b,u)) :
    u.tokens = ts ∧ BindingSyntax ts r recFlag i b u.index := by
  have tail {j head} (hg : HeadSyntax ts recFlag i head j)
      (hh : (do
        let a ← annotation
        expect "="
        return Binding.mk head a (← rhs) : P _).run ⟨ts,j⟩ = .ok (b,u)) :
      u.tokens = ts ∧ BindingSyntax ts r recFlag i b u.index := by
    obtain ⟨_,_,ha,hh⟩ := step annotated hh
    obtain ⟨he,hh⟩ := expectedStep hh
    obtain ⟨_,_,hr,hh⟩ := step hp hh
    cases hh
    exact ⟨rfl,.bind hg ha he hr⟩
  cases recFlag <;> simp only [binding, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  · obtain ⟨p,k,⟨hc,_⟩,hh⟩ := step (r := fun i p j => PatternSyntax ts .pat i p j ∧ ¬ SymbolAt ts j "::")
      (fun _ _ _ => pat_sound) h
    split at hh
    · exact tail (bare_function hc ‹_›) hh
    · exact tail (.value hc ‹_›) hh
  · obtain ⟨f,k,hf,hh⟩ := step (fun _ _ _ => name_sound) h
    obtain ⟨ps,l,⟨hne,hs⟩,hh⟩ := step (r := fun i ps j => ps ≠ [] ∧ Series Eq (PatternSyntax ts .atom) i ps j)
      (fun _ _ _ => atomicPats_sound) hh
    exact tail (.function hf hne hs) hh

end Silmaril.Proofs.Logic.Lem.Surface.Parser
