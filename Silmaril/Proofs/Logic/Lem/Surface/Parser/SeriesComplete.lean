module

public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem many_complete {α sep r} {test : P Bool} {p : P α} {xs}
    (ht : ∀ a b x c, sep a b → r b x c →
      a < c ∧ Reads test ts a true b ∧ Reads p ts b x c)
    (hs : Series sep r i xs j) (hj : j < ts.size) (hf : Reads test ts j false j) :
    Reads (many test p) ts i xs j := by
  have go : i ≤ j ∧ ∀ acc n, j-i < n →
      Reads (manyLoop test p acc n) ts i (acc.reverse ++ xs) j := by
    induction hs with
    | nil =>
      refine ⟨by omega, fun acc n hn => ?_⟩
      cases n with
      | zero => omega
      | succ n => rw [Reads,manyLoop,run_bind_ok hf,List.append_nil]; rfl
    | cons ha hx _ ih =>
      obtain ⟨hi,hb,hp⟩ := ht _ _ _ _ ha hx
      obtain ⟨hk,ih⟩ := ih hj hf
      refine ⟨by omega, fun acc n hn => ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        simp only [Reads,manyLoop,run_bind_ok hb,↓reduceIte,run_bind_ok hp]
        simpa only [Reads,List.reverse_cons,List.append_assoc,List.singleton_append] using
          ih (_::acc) n (by omega)
  exact go.2 [] (ts.size-i) (by have := go.1; omega)

private theorem nameStart_yes {x} (h : NameSyntax ts i x j) : Reads nameStart ts i true i := by
  cases h with
  | plain ht =>
    obtain ⟨_,ht⟩ := ht
    simp only [Reads,nameStart,run_bind_ok peek_run,ht,Option.getD_some]
    rfl
  | infixName ha hb _ hop _ =>
    obtain ⟨g,ha⟩ := ha
    have he : (current 1).run ⟨ts,i⟩ = .ok (ts[i+1]?.getD ⟨.eof,default,.adjacent⟩,⟨ts,i⟩) := rfl
    simp only [Reads,nameStart,run_bind_ok peek_run,ha,Option.getD_some,run_bind_ok he,hb,hop]
    rfl

theorem name_complete {x} (h : NameSyntax ts i x j) : Reads name ts i x j := by
  have ht := nameStart_yes h
  cases h with
  | plain h => exact name_plain h
  | infixName ha hb hc _ hs =>
    obtain ⟨g,ha⟩ := ha
    unfold PrefixSpacing at hs
    simp only [Reads,name,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,
      ha,Option.getD_some,run_bind_ok ht,↓reduceIte,run_bind_ok (expect_yes ⟨_,g,ha⟩),
      hb,run_bind_ok next_run,hc,run_bind_ok (expect_yes ⟨_,_,hc⟩)]
    split
    · simp only [pure_bind,finish_run _ _ hc]
    · rename_i hn
      apply False.elim
      apply hn
      simpa only [hb,hc,Option.getD_some,Bool.or_eq_true,Bool.and_eq_true,gap_beq,and_assoc] using hs

theorem path_complete {x} (h : PathSyntax ts i x j) (hj : j < ts.size) (hf : ¬ SymbolAt ts j ".") :
    Reads path ts i x j := by
  obtain ⟨k,hn,hs⟩ := h
  have hr : Reads (many (accept ".") name) ts k x.rest j := by
    refine many_complete ?_ hs hj (accept_no hf)
    rintro _ _ _ _ ⟨ht,rfl⟩ hx
    exact ⟨by have := (name_covers hx).1; omega,accept_yes ht,name_complete hx⟩
  rw [Reads,path,run_bind_ok (name_complete hn),run_bind_ok hr]
  rfl

private abbrev here (ts : Array Token) (i : Nat) :=
  (ts[i]?.getD ⟨.eof,default,.adjacent⟩).kind

private theorem here_at {k s} (ht : At ts i k s) : here ts i = k := by
  obtain ⟨_,he⟩ := ht
  simp [here,he]

private theorem at_exclude {op} (h : here ts i ≠ .sym op) : ¬ SymbolAt ts i op :=
  fun ho => h (here_at ho.choose_spec)

theorem delimited_bound {xs} (h : Delimited ts i xs) : i < ts.size := by
  rcases h with ⟨_,ht⟩ | ⟨_,⟨_,ht⟩,_⟩ <;> exact in_bounds ht

theorem delimited_exclude {xs op} (h : Delimited ts i xs) (hm : op ∈ xs) : ¬ SymbolAt ts i op := by
  rcases h with ⟨_,ht⟩ | ⟨a,⟨_,ht⟩,ha⟩
  · exact excludes ht (by simp)
  · exact excludes ht (by intro he; cases he; contradiction)

private theorem name_first {x} (h : NameSyntax ts i x j) :
    (∃ x, here ts i = .name x) ∨ here ts i = .sym "(" := by
  cases h with
  | plain ht => exact .inl ⟨_,here_at ht⟩
  | infixName ht => exact .inr (here_at ht)

private def NonOp (k : Kind) : Prop := ∀ op, k = .sym op → infixInfo op = none

private theorem nameStart_paren {s} (ht : At ts i (.sym "(") s) (hn : NonOp (here ts (i+1))) :
    Reads nameStart ts i false i := by
  obtain ⟨b,hb,hm⟩ := nameStart_run ts i
  cases b
  · exact hb
  · rcases hm rfl with ⟨_,_,hh⟩ | ⟨_,_,_,_,hh,hf⟩
    · cases (here_at hh).symm.trans (here_at ht)
    · rw [hn _ (here_at hh)] at hf; cases hf

private theorem nameStart_no {k s} (ht : At ts i k s) (hn : ∀ x, k ≠ .name x) (ho : k ≠ .sym "(") :
    Reads nameStart ts i false i := by
  obtain ⟨b,hb,hm⟩ := nameStart_run ts i
  cases b
  · exact hb
  · rcases hm rfl with ⟨_,_,hh⟩ | ⟨_,_,_,hh,_⟩
    · exact (hn _ ((here_at ht).symm.trans (here_at hh))).elim
    · exact (ho ((here_at ht).symm.trans (here_at hh))).elim

-- Capture the intervals of all children, including the token just after
-- each child. The surrounding grammar supplies the last boundary.
private theorem series_context {α sep} {item next : Nat → α → Nat → Prop} {xs}
    {boundary : Nat → Prop} (hs : Series sep item i xs j)
    (ha : ∀ a b x c, sep a b → item b x c → a ≤ b ∧ b < c ∧ boundary a)
    (hb : boundary j)
    (hc : ∀ a x b, item a x b → i ≤ a → b ≤ j → boundary b → next a x b) :
    i ≤ j ∧ boundary i ∧ Series sep next i xs j := by
  induction hs with
  | nil => exact ⟨by omega,hb,.nil⟩
  | cons hr hx _ ih =>
    obtain ⟨hi,hk,ht⟩ := ha _ _ _ _ hr hx
    obtain ⟨hj,he,hs⟩ := ih hb (fun _ _ _ hx h => hc _ _ _ hx (by omega))
    exact ⟨by omega,ht,.cons hr (hc _ _ _ hx hi hj he) hs⟩

private theorem series_extend {α r s k} {xs : List α} (hc : Covers ts i j s) (hs : Series Eq r j xs k)
    (hp : ∀ a x b, r a x b → ∃ t, Covers ts a b t) : ∃ t, Covers ts i k t := by
  induction hs generalizing s with
  | nil => exact ⟨_,hc⟩
  | cons he hx _ ih => cases he; exact ih (covers_join hc (hp _ _ _ hx).choose_spec (by omega))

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

end Silmaril.Proofs.Logic.Lem.Surface.Parser
