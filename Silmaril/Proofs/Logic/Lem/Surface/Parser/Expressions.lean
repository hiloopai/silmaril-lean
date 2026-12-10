module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Infix

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private theorem series_le {α sep} {r : Nat → α → Nat → Prop} {xs}
    (h : Series sep r i xs j) (hf : ∀ i j, sep i j → i ≤ j)
    (hg : ∀ i x j, r i x j → i ≤ j) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons ha hb _ ih => exact Nat.le_trans (hf _ _ ha) (Nat.le_trans (hg _ _ _ hb) ih)

private theorem pats_le {ps} (h : Series Eq (PatternSyntax ts .atom) i ps j) : i ≤ j :=
  series_le h (fun _ _ => Nat.le_of_eq) (fun _ _ _ hx => Nat.le_of_lt hx.covers.1)

private theorem head_le {r x} (h : HeadSyntax ts r i x j) : i ≤ j := by
  cases h with
  | function hn _ hp => exact Nat.le_trans (Nat.le_of_lt hn.covers.1) (pats_le hp)
  | value hp _ => exact Nat.le_of_lt hp.covers.1

private theorem ann_le {a} (h : AnnotationSyntax ts i a j) : i ≤ j := by
  cases h with
  | none => omega
  | some _ ht => have := ht.covers.1; omega

private theorem cov_lt {s} (h : Covers ts i j s) : i < j := h.1

theorem expr_covers {lev x} (h : ExprSyntax ts lev i x j) : Covers ts i j x.span := by
  induction h using ExprSyntax.rec
    (motive_2 := fun i _ j _ => i ≤ j)
    (motive_3 := fun i _ j _ => i ≤ j)
    (motive_4 := fun i _ j _ => i ≤ j)
    (motive_5 := fun i _ j _ => i ≤ j)
    (motive_6 := fun i _ j _ => i ≤ j)
    (motive_7 := fun i _ j _ => i ≤ j)
    (motive_8 := fun i _ j _ => i ≤ j)
    (motive_9 := fun i _ j _ => i ≤ j)
    (motive_10 := fun i _ j _ => i ≤ j)
    (motive_11 := fun i _ j _ => i ≤ j)
    (motive_12 := fun _ _ i x j _ => Covers ts i j x.span)
    (motive_13 := fun i _ j _ => i ≤ j)
    (motive_14 := fun i _ j _ => i ≤ j) with
  | ident _ hc _ | select _ _ _ hc _ => exact hc
  | literal ht | backend ht | nvar ht => exact covers_one ht (by simp)
  | typed hl _ _ ht hr ih => exact bracket hl hr (by have := ht.covers.1; have := ih.1; omega)
  | index _ _ hn hr ih => exact covers_join ih (covers_one hr (by simp)) (by have := hn.progress; omega)
  | slice _ _ hm _ _ hn hr ih =>
    exact covers_join ih (covers_one hr (by simp)) (by have := hm.progress; have := hn.progress; omega)
  | ite hl _ _ _ _ _ a b c => exact covers_join (covers_one hl (by simp)) c (by have := a.1; have := b.1; omega)
  | lambda hl _ hs _ _ ih => exact covers_join (covers_one hl (by simp)) ih (by have := pats_le hs; omega)
  | quant hl _ _ _ _ _ ih | letIn hl _ _ _ _ ih => exact covers_join (covers_one hl (by simp)) ih (by omega)
  | doBlock hl hm _ _ _ hr _ ih => exact bracket hl hr (by have := hm.covers.choose_spec.1; have := ih.1; omega)
  | name hx => exact Nat.le_of_lt hx.covers.1
  | domain _ hp _ _ _ ih | arm hp _ _ ih | bind hp _ _ _ ih => have := hp.covers.1; have := ih.1; omega
  | _ =>
    intros
    first
    | assumption
    | exact covers_join (by assumption) (by assumption) (by omega)
    | exact bracket (by assumption) (by assumption) (by grind only [→ cov_lt])
    | have := (show PathSyntax _ _ _ _ from by assumption).covers.choose_spec.1
      grind only [→ cov_lt]
    | grind only [→ cov_lt, Separator, → head_le, → ann_le]

private theorem path_stop {p} (h : path.run ⟨ts,i⟩ = .ok (p,u)) : ¬ SymbolAt ts u.index "." := by
  have loop (n : Nat) (acc : List Name) {xs i v}
      (h : (manyLoop (accept ".") name acc n).run ⟨ts,i⟩ = .ok (xs,v)) : ¬ SymbolAt ts v.index "." := by
    induction n generalizing i acc with
    | zero => rw [manyLoop] at h; cases h
    | succ n ih =>
      rw [manyLoop] at h
      by_cases hs : SymbolAt ts i "."
      · simp only [run_bind_ok (accept_yes hs), ↓reduceIte] at h
        obtain ⟨_,_,_,h⟩ := step (fun _ _ _ => name_sound) h
        exact ih _ h
      · rw [run_bind_ok (accept_no hs)] at h
        cases h
        exact hs
  obtain ⟨_,j,_,h⟩ := step (fun _ _ _ => name_sound) h
  obtain ⟨_,_,ht,h⟩ := bind_inv h
  cases h
  exact loop (ts.size-j) [] ht

private theorem either_sound {a b} :
    Sound ts (eitherSym a b) (fun i k j => SymbolAt ts i (if k then a else b) ∧ j = i+1) := by
  intro i k u h
  unfold eitherSym at h
  by_cases ha : SymbolAt ts i a
  · rw [run_bind_ok (accept_yes ha)] at h; cases h; exact ⟨rfl,ha,rfl⟩
  simp only [run_bind_ok (accept_no ha), Bool.false_eq_true, ↓reduceIte] at h
  by_cases hb : SymbolAt ts i b
  · rw [run_bind_ok (accept_yes hb)] at h; cases h; exact ⟨rfl,hb,rfl⟩
  rw [run_bind_ok (accept_no hb)] at h; cases h

private theorem patStep : Sound ts pat (PatternSyntax ts .pat) :=
  fun _ _ _ h => ⟨(pat_sound h).1,(pat_sound h).2.1⟩

private abbrev Full (ts : Array Token) := ExprSyntax ts .full

private theorem binders_sound {full : P Expr} (hf : Sound ts full (Full ts)) :
    Sound ts (binders full) (fun i bs j => bs ≠ [] ∧ Series Eq (QuantBinder ts) i bs j) := by
  intro i bs u h
  apply some_series _ _ h
  · intro k
    obtain ⟨b,hb,_⟩ := nameStart_run ts k
    simp only [run_bind_ok hb, run_bind_ok atSym_run]
    exact ⟨_,rfl⟩
  · intro k x v hh
    obtain ⟨b,hb,_⟩ := nameStart_run ts k
    rw [run_bind_ok hb] at hh
    split at hh
    · obtain ⟨_,_,hn,hh⟩ := step (fun _ _ _ => name_sound) hh
      cases hh
      exact ⟨rfl,.name hn⟩
    · obtain ⟨hl,hh⟩ := expectedStep hh
      obtain ⟨_,_,hp,hh⟩ := step patStep hh
      obtain ⟨s,_,⟨hs,rfl⟩,hh⟩ := step either_sound hh
      obtain ⟨_,_,he,hh⟩ := step hf hh
      obtain ⟨hr,hh⟩ := expectedStep hh
      cases hh
      exact ⟨rfl,.domain hl hp hs he hr⟩

private theorem finish_last {α s} (hc : Covers ts i j s) (a : Position) (x : α) :
    (finish a x).run ⟨ts,j⟩ = .ok (⟨⟨a,s.stop⟩,x⟩,⟨ts,j⟩) := by
  obtain ⟨_,_,_,_,_,_,⟨g,he⟩,_,_,rfl⟩ := hc
  simp [finish,he]; rfl

private theorem rightExpr_sound {full : P Expr}
    (hr : Sound ts full (fun i e j => Full ts i e j ∧ InfixStop ts j 1)) :
    Sound ts (rightExpr full) (fun i e j => ExprSyntax ts .right i e j ∧ InfixStop ts j 1) := by
  have hf : Sound ts full (Full ts) := fun _ _ _ h => ⟨(hr _ _ _ h).1,(hr _ _ _ h).2.1⟩
  intro i e u h
  simp only [rightExpr,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run] at h
  split at h <;> simp only [bind_assoc, pure_bind, run_bind_ok next_run] at h
  · rename_i ht
    obtain ⟨s,g,he⟩ := symbol_of_peek ht
    obtain ⟨_,_,hc,h⟩ := step hf h
    obtain ⟨ha,h⟩ := expectedStep h
    obtain ⟨_,_,hy,h⟩ := step hf h
    obtain ⟨hb,h⟩ := expectedStep h
    obtain ⟨_,_,⟨hx,hs⟩,h⟩ := step hr h
    simp only [he, Option.getD_some, finish_last (expr_covers hx)] at h
    cases h
    exact ⟨rfl,.ite ⟨g,he⟩ hc ha hy hb hx,hs⟩
  · rename_i ht
    obtain ⟨s,g,he⟩ := symbol_of_peek ht
    obtain ⟨_,_,hb,h⟩ := step (fun _ _ _ => binding_sound hf) h
    obtain ⟨hi,h⟩ := expectedStep h
    obtain ⟨_,_,⟨hx,hs⟩,h⟩ := step hr h
    simp only [he, Option.getD_some, finish_last (expr_covers hx)] at h
    cases h
    exact ⟨rfl,.letIn ⟨g,he⟩ hb hi hx,hs⟩
  · rename_i ht
    obtain ⟨s,g,he⟩ := symbol_of_peek ht
    obtain ⟨_,_,⟨hn,hp⟩,h⟩ := step (r := fun i ps j => ps ≠ [] ∧ Series Eq (PatternSyntax ts .atom) i ps j)
      (fun _ _ _ => atomicPats_sound) h
    obtain ⟨ha,h⟩ := expectedStep h
    obtain ⟨_,_,⟨hx,hs⟩,h⟩ := step hr h
    simp only [he, Option.getD_some, finish_last (expr_covers hx)] at h
    cases h
    exact ⟨rfl,.lambda ⟨g,he⟩ hn hp ha hx,hs⟩
  · obtain ⟨_,_,⟨⟨s,g,he⟩,rfl⟩,h⟩ := step either_sound h
    obtain ⟨_,_,⟨hn,hp⟩,h⟩ := step (binders_sound hf) h
    obtain ⟨ha,h⟩ := expectedStep h
    obtain ⟨_,_,⟨hx,hs⟩,h⟩ := step hr h
    simp only [he, Option.getD_some, finish_last (expr_covers hx)] at h
    cases h
    exact ⟨rfl,.quant ⟨g,he⟩ hn hp ha hx,hs⟩

private theorem arms_sound {full : P Expr} (hf : Sound ts full (Full ts)) :
    Sound ts (arms full) (fun i xs k => ∃ j r, Branches ts i xs j ∧ At ts j (.sym "end") r ∧ k = j+1) := by
  have hp : Sound ts (do let p ← pat; expect "->"; return (p, ← full)) (Branch ts) := by
    intro i x u h
    obtain ⟨_,_,hp,h⟩ := step patStep h
    obtain ⟨ha,h⟩ := expectedStep h
    obtain ⟨_,_,he,h⟩ := step hf h
    cases h
    exact ⟨rfl,.arm hp ha he⟩
  intro i xs u h
  unfold arms at h
  obtain ⟨a,j,hs,h⟩ := step (r := fun i a j => if a then Separator ts "|" i j else i = j)
    (accept_separator "|") h
  obtain ⟨_,_,⟨_,_,_,rfl,hx,hxs⟩,h⟩ := step (sepBy_sound hp) h
  obtain ⟨⟨r,hr⟩,h⟩ := expectedStep h
  cases h
  exact ⟨rfl,_,r,.arms (by cases a <;> simp_all) hx hxs,hr,rfl⟩

private theorem doBind_sound {full : P Expr} (hf : Sound ts full (Full ts)) :
    Sound ts (do let p ← pat; expect "<-"; let e ← full; expect ";"; return (p,e)) (DoBind ts) := by
  intro i x u h
  obtain ⟨_,_,hp,h⟩ := step patStep h
  obtain ⟨ha,h⟩ := expectedStep h
  obtain ⟨_,_,he,h⟩ := step hf h
  obtain ⟨hs,h⟩ := expectedStep h
  cases h
  exact ⟨rfl,.bind hp ha he hs⟩

private theorem ident_path {p r x id} (h : ExprSyntax ts (.op p r) i x j)
    (he : x.val = .ident id) : PathSyntax ts i id j := by
  cases h with
  | op tree =>
    cases tree with
    | bin => unfold binary join at he; split at he <;> cases he
    | ext hx => cases hx <;> cases he
    | app hx =>
      cases hx with
      | apply => cases he
      | app hf =>
        cases hf <;> try cases he
        rename_i ha
        cases ha <;> try cases he
        · assumption
        · split at he <;> cases he

private abbrev ReadSound (ts : Array Token) (read : ReadExpr) :=
  ∀ p r, Sound ts (read p r) (ExprSyntax ts (.op p r))

private theorem record_sound {read : ReadExpr} (hf : ReadSound ts read)
    {a x} (hl : At ts i (.sym "<|") a)
    (h : (recordExpr read >>= finish a.start).run ⟨ts,i+1⟩ = .ok (x,u)) :
    u.tokens = ts ∧ ExprSyntax ts .atom i x u.index := by
  simp only [recordExpr, bind_assoc] at h
  obtain ⟨e,j,he,h⟩ := step (hf _ _) h
  by_cases hw : SymbolAt ts j "with"
  · simp only [run_bind_ok (accept_yes hw), ↓reduceIte,bind_assoc,pure_bind] at h
    obtain ⟨_,_,⟨hn,hs⟩,h⟩ := step (semiList_sound (assignment_sound (hf _ _))) h
    obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
    exact ⟨rfl,.update hl he hw (hn rfl) hs hr⟩
  simp only [run_bind_ok (accept_no hw),Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i id heq
    simp only [bind_assoc,pure_bind] at h
    obtain ⟨hs,h⟩ := expectedStep h
    obtain ⟨_,_,hx,h⟩ := step (hf _ _) h
    obtain ⟨_,⟨tt,_⟩,hh,h⟩ := bind_inv h
    obtain ⟨ht,hys⟩ := semiTail_sound (assignment_sound (hf _ _)) (.field (ident_path he heq) hs hx) hh
    change tt = ts at ht
    subst tt
    obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
    exact ⟨rfl,.record hl (by simp) hys hr⟩
  · cases h

private theorem collection_sound {full : P Expr} (hf : Sound ts full (Full ts))
    {l : Bool} {a x} (hl : At ts i (.sym (if l then "[" else "{")) a)
    (h : (collection full l >>= finish a.start).run ⟨ts,i+1⟩ = .ok (x,u)) :
    u.tokens = ts ∧ ExprSyntax ts .atom i x u.index := by
  simp only [collection,bind_assoc] at h
  by_cases hc : SymbolAt ts (i+1) (if l then "]" else "}")
  · obtain ⟨r,g,he⟩ := hc
    simp only [run_bind_ok (accept_yes ⟨r,g,he⟩), ↓reduceIte, pure_bind,finish_run _ _ he] at h
    cases h
    exact ⟨rfl,.collection hl .nil ⟨g,he⟩⟩
  simp only [run_bind_ok (accept_no hc),Bool.false_eq_true, ↓reduceIte,bind_assoc,pure_bind] at h
  obtain ⟨e,j,he,h⟩ := step hf h
  by_cases hb : SymbolAt ts j "|"
  · simp only [run_bind_ok (accept_yes hb), ↓reduceIte, comprehension,bind_assoc,run_bind_ok current_run] at h
    by_cases ha : SymbolAt ts (j+1) "forall"
    · simp only [run_bind_ok (accept_yes ha), ↓reduceIte, bind_assoc] at h
      obtain ⟨_,k,⟨hn,hs⟩,h⟩ := step (binders_sound hf) h
      rw [run_bind_ok atSym_run] at h
      split at h
      · rename_i hd
        simp only [Bool.and_eq_true, sym_test] at hd
        have : l = false := by cases l <;> simp_all
        subst l
        obtain ⟨_,g,ha⟩ := ha
        simp only [ha,Option.getD_some,bind_assoc,pure_bind,run_bind_ok next_run] at h
        obtain ⟨_,_,hy,h⟩ := step hf h
        rw [run_bind_ok (finish_last (expr_covers hy) _ _)] at h
        obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.setComp hl he hb (.op (.ext (.quant (all := true) ⟨g,ha⟩ hn hs (symbol_of_peek hd.2) hy))) hr⟩
      · simp only [bind_assoc,pure_bind] at h
        obtain ⟨hd,h⟩ := expectedStep h
        obtain ⟨_,_,hy,h⟩ := step hf h
        obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.comp hl he hb ha hn hs hd hy hr⟩
    · simp only [run_bind_ok (accept_no ha),Bool.false_eq_true, ↓reduceIte] at h
      cases l <;> simp only [Bool.false_eq_true, ↓reduceIte,bind_assoc,pure_bind] at h
      · obtain ⟨_,_,hy,h⟩ := step hf h
        obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.setComp hl he hb hy hr⟩
      · cases h
  · simp only [run_bind_ok (accept_no hb),Bool.false_eq_true, ↓reduceIte,bind_assoc,pure_bind] at h
    obtain ⟨_,⟨tt,_⟩,hh,h⟩ := bind_inv h
    obtain ⟨ht,hs⟩ := semiTail_sound hf he hh
    change tt = ts at ht
    subst tt
    obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
    exact ⟨rfl,.collection hl hs hr⟩

private theorem atomExpr_sound {read : ReadExpr} (hf : ReadSound ts read) :
    Sound ts (atomExpr read) (ExprSyntax ts .atom) := by
  intro i x u h
  obtain ⟨b,hb,_⟩ := nameStart_run ts i
  simp only [atomExpr, located, bind_assoc, run_bind_ok current_run, run_bind_ok hb] at h
  cases b with
  | true =>
    simp only [↓reduceIte, bind_assoc,pure_bind] at h
    obtain ⟨id,j,⟨hid,hs⟩,h⟩ := step (r := fun i id j => PathSyntax ts i id j ∧ ¬ SymbolAt ts j ".")
      (fun _ _ _ h => ⟨(path_sound h).1,(path_sound h).2,path_stop h⟩) h
    obtain ⟨r,hc⟩ := hid.covers
    rw [current_start hc, finish_cover hc] at h
    cases h
    exact ⟨rfl,.ident hid hc hs⟩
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
        exact ⟨rfl,.literal ⟨g,he⟩⟩
      · rw [finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.backend ⟨g,he⟩⟩
      · rw [finish_run _ _ he] at h
        cases h
        exact ⟨rfl,.nvar ⟨g,he⟩⟩
      · by_cases hc : SymbolAt ts (i+1) ")"
        · obtain ⟨r,b,hr⟩ := hc
          simp only [run_bind_ok (accept_yes ⟨r,b,hr⟩), ↓reduceIte,pure_bind,finish_run _ _ hr] at h
          cases h
          exact ⟨rfl,.unit ⟨g,he⟩ ⟨b,hr⟩⟩
        simp only [run_bind_ok (accept_no hc), Bool.false_eq_true, ↓reduceIte,bind_assoc] at h
        obtain ⟨_,_,hx,h⟩ := step (hf _ _) h
        rw [run_bind_ok peek_run] at h
        split at h <;> simp only [bind_assoc,pure_bind,run_bind_ok next_run] at h
        · rename_i ht
          obtain ⟨_,_,hy,h⟩ := step tyStep h
          obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.typed ⟨g,he⟩ hx (symbol_of_peek ht) hy hr⟩
        · rename_i ht
          obtain ⟨_,_,⟨_,_,_,rfl,hy,hys⟩,h⟩ := step (sepBy_sound (hf _ _)) h
          obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.tuple ⟨g,he⟩ hx (by simp) (.cons ⟨symbol_of_peek ht,rfl⟩ hy hys) hr⟩
        · obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
          exact ⟨rfl,.paren ⟨g,he⟩ hx hr⟩
      · obtain ⟨_,_,hx,h⟩ := step (hf _ _) h
        obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.block ⟨g,he⟩ hx hr⟩
      · exact collection_sound (hf _ _) (l := true) ⟨g,he⟩ h
      · exact collection_sound (hf _ _) (l := false) ⟨g,he⟩ h
      · obtain ⟨_,_,⟨_,hs⟩,h⟩ := step (semiList_sound (hf _ _)) h
        obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.vector ⟨g,he⟩ hs hr⟩
      · exact record_sound hf ⟨g,he⟩ h
      · obtain ⟨_,_,hx,h⟩ := step (hf _ _) h
        obtain ⟨hw,h⟩ := expectedStep h
        obtain ⟨_,_,⟨_,_,hs,⟨g',hr⟩,rfl⟩,h⟩ := step (arms_sound (hf _ _)) h
        rw [finish_run _ _ hr] at h
        cases h
        exact ⟨rfl,.cases ⟨g,he⟩ hx hw hs ⟨g',hr⟩⟩
      · obtain ⟨_,_,⟨_,_,hs,⟨g',hr⟩,rfl⟩,h⟩ := step (arms_sound (hf _ _)) h
        rw [finish_run _ _ hr] at h
        cases h
        exact ⟨rfl,.function ⟨g,he⟩ hs ⟨g',hr⟩⟩
      · obtain ⟨_,_,hm,h⟩ := step (fun _ _ _ => path_sound) h
        obtain ⟨_,_,⟨hs,_⟩,h⟩ := step (many_test (patternStart_run ts) (doBind_sound (hf _ _))) h
        obtain ⟨hi,h⟩ := expectedStep h
        obtain ⟨_,_,hx,h⟩ := step (hf _ _) h
        obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
        exact ⟨rfl,.doBlock ⟨g,he⟩ hm hs hi hx hr⟩
      · cases h

private theorem lengthStep : Sound ts length (LengthSyntax (At ts) .sum) :=
  fun _ _ _ h => ⟨(length_sound h).1,(length_sound h).2.1⟩

private theorem field_sound {read : ReadExpr} (hf : ReadSound ts read) :
    Sound ts (fieldExpr read) (ExprSyntax ts .field) := by
  intro i x u h
  unfold fieldExpr at h
  obtain ⟨e,j,he,h⟩ := step (atomExpr_sound hf) h
  by_cases hd : SymbolAt ts j "."
  · simp only [run_bind_ok (accept_yes hd), ↓reduceIte] at h
    obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨s,hc⟩ := hp.covers
    rw [finish_last hc] at h
    cases h
    exact ⟨rfl,.select he hd hp (covers_join (expr_covers he) hc (by omega))⟩
  simp only [run_bind_ok (accept_no hd), Bool.false_eq_true, ↓reduceIte] at h
  by_cases ha : SymbolAt ts j ".["
  · simp only [run_bind_ok (accept_yes ha), ↓reduceIte] at h
    obtain ⟨_,k,hm,h⟩ := step lengthStep h
    by_cases hs : SymbolAt ts k "."
    · simp only [run_bind_ok (accept_yes hs), ↓reduceIte,pure_bind] at h
      obtain ⟨ht,h⟩ := expectedStep h
      obtain ⟨_,_,hn,h⟩ := step lengthStep h
      obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
      exact ⟨rfl,.slice he ha hm hs ht hn hr⟩
    · simp only [run_bind_ok (accept_no hs),Bool.false_eq_true,↓reduceIte,pure_bind] at h
      obtain ⟨_,hr,rfl,rfl⟩ := closeStep h
      exact ⟨rfl,.index he ha hm hr⟩
  rw [run_bind_ok (accept_no ha)] at h
  cases h
  exact ⟨rfl,.field he⟩

private theorem field_test (ts : Array Token) (i : Nat) : ∃ b, Reads fieldStart ts i b i := by
  simp only [Reads,fieldStart,run_bind_ok peek_run]
  exact ⟨_,rfl⟩

private theorem apply_fold {k f xs} (hx : ExprSyntax ts .app i f j)
    (hs : Series Eq (ExprSyntax ts .field) j xs k) :
    ExprSyntax ts .app i (xs.foldl (join ExprNode.app) f) k := by
  induction hs generalizing f with
  | nil => exact hx
  | cons he a _ ih => subst_vars; exact ih (.apply hx a)

private theorem application_sound {read : ReadExpr} (hf : ReadSound ts read) :
    Sound ts (application read) (ExprSyntax ts .app) := by
  intro i x u h
  obtain ⟨_,_,he,h⟩ := step (field_sound hf) h
  obtain ⟨_,_,⟨hs,_⟩,h⟩ := step (many_test (field_test ts) (field_sound hf)) h
  cases h
  exact ⟨rfl,apply_fold (.app he) hs⟩

private abbrev Result (ts : Array Token) := ExprResult ts (ExprSyntax ts .app) (ExprSyntax ts .right)

private theorem remaining_run : remaining.run ⟨ts,i⟩ = .ok (ts.size-i,⟨ts,i⟩) := rfl

private theorem exprP_sound (n : Nat) : ∀ p r, Sound ts (exprP n p r) (Result ts p r) := by
  induction n with
  | zero => intro _ _ _ _ _ h; rw [exprP] at h; cases h
  | succ n ih =>
    have hf : ReadSound ts (exprP n) := fun _ _ _ _ _ h =>
      ⟨(ih _ _ _ _ _ h).1,.op (ih _ _ _ _ _ h).2.1.1⟩
    intro p r i x u h
    obtain ⟨b,hb⟩ : ∃ b, Reads rightStart ts i b i := by
      simp only [Reads,rightStart,run_bind_ok peek_run]
      exact ⟨_,rfl⟩
    rw [exprP,run_bind_ok hb] at h
    split at h
    · rename_i ht
      have : r = true := (Bool.and_eq_true_iff.mp ht).1
      subst r
      obtain ⟨he,hx,hs⟩ := rightExpr_sound (fun _ _ _ h =>
        ⟨(hf _ _ _ _ _ h).1,(hf _ _ _ _ _ h).2,(ih _ _ _ _ _ h).2.2⟩) _ _ _ h
      have no op w a (ho : OperatorAt ts u.index op w a) : False :=
        Nat.not_lt_of_ge (infix_tiers ho.2).1 (hs _ _ _ ho)
      exact ⟨he,⟨.ext hx, fun op w a h => (no op w a h).elim⟩, fun op w a h => (no op w a h).elim⟩
    · obtain ⟨_,j,hx,h⟩ := step (application_sound hf) h
      rw [run_bind_ok remaining_run] at h
      exact infixTail_sound ih ⟨.app hx, fun _ _ _ _ => .app hx⟩ (ts.size-j) h

theorem expr_sound {x} (h : expr.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ ExprSyntax ts .full i x u.index ∧ InfixStop ts u.index 1 := by
  rw [expr,run_bind_ok remaining_run] at h
  obtain ⟨he,hr,hs⟩ := exprP_sound (ts.size-i) 1 true _ _ _ h
  exact ⟨he,.op hr.1,hs⟩

theorem fieldArgs_sound {xs} (h : fieldArgs.run ⟨ts,i⟩ = .ok (xs,u)) :
    u.tokens = ts ∧ Series Eq (ExprSyntax ts .field) i xs u.index := by
  have hf : ReadSound ts (exprP (ts.size-i)) := fun _ _ _ _ _ h =>
    ⟨(exprP_sound _ _ _ _ _ _ h).1,.op (exprP_sound _ _ _ _ _ _ h).2.1.1⟩
  rw [fieldArgs,run_bind_ok remaining_run] at h
  obtain ⟨he,hs,_⟩ := many_test (field_test ts) (field_sound hf) _ _ _ h
  exact ⟨he,hs⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
