module

public import Silmaril.Logic.Lem.Surface.Parser.Types.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

theorem bind_inv {α β} {s : Cursor} {p : P α} {f : α → P β} {x}
    (h : (p >>= f).run s = .ok (x,u)) :
    ∃ y v, p.run s = .ok (y,v) ∧ (f y).run v = .ok (x,u) := by
  cases he : p.run s with
  | error => rw [StateT.run_bind, he] at h; cases h
  | ok pair =>
    obtain ⟨y,v⟩ := pair
    rw [run_bind_ok he] at h
    exact ⟨y,v,rfl,h⟩

section Many

variable {α : Type} {test : P Bool} {p : P α} {sep : Nat → Nat → Prop} {item : Nat → α → Nat → Prop}

private theorem manyLoop_series
    (ht : ∀ i b u, test.run ⟨ts,i⟩ = .ok (b,u) → u.tokens = ts ∧
      (if b then sep i u.index else i = u.index))
    (hp : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    (n : Nat) (acc : List α) {xs} (h : (manyLoop test p acc n).run ⟨ts,i⟩ = .ok (xs,u)) :
    ∃ ys, xs = acc.reverse ++ ys ∧ u.tokens = ts ∧ Series sep item i ys u.index ∧
      (ys = [] → Reads test ts i false i) := by
  induction n generalizing i acc with
  | zero => rw [manyLoop] at h; cases h
  | succ n ih =>
    rw [manyLoop] at h
    obtain ⟨b,⟨tt,j⟩,hb,h⟩ := bind_inv h
    obtain ⟨ht',hj⟩ := ht _ _ _ hb
    change tt = ts at ht'
    subst tt
    cases b with
    | false =>
      change i = j at hj
      subst j
      cases h
      exact ⟨[],by simp,rfl,.nil,fun _ => hb⟩
    | true =>
      obtain ⟨x,⟨tt,k⟩,hx,h⟩ := bind_inv h
      obtain ⟨ht',hk⟩ := hp _ _ _ hx
      change tt = ts at ht'
      subst tt
      obtain ⟨ys,he,hu,hs,_⟩ := ih (x::acc) h
      exact ⟨x::ys, by simp [he], hu, .cons hj hk hs, by simp⟩

theorem many_series
    (ht : ∀ i b u, test.run ⟨ts,i⟩ = .ok (b,u) → u.tokens = ts ∧
      (if b then sep i u.index else i = u.index))
    (hp : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    {xs} (h : (many test p).run ⟨ts,i⟩ = .ok (xs,u)) :
    u.tokens = ts ∧ Series sep item i xs u.index ∧ (xs = [] → Reads test ts i false i) := by
  obtain ⟨ys,rfl,hs⟩ := manyLoop_series ht hp (ts.size-i) [] h
  exact hs

theorem accept_separator (op : String) (i b u) (h : (accept op).run ⟨ts,i⟩ = .ok (b,u)) :
    u.tokens = ts ∧ (if b then Separator ts op i u.index else i = u.index) := by
  by_cases ht : SymbolAt ts i op
  · rw [accept_yes ht] at h; cases h; exact ⟨rfl,ht,rfl⟩
  · rw [accept_no ht] at h; cases h; exact ⟨rfl,rfl⟩

end Many

theorem some_series {α} {test : P Bool} {p : P α} {item : Nat → α → Nat → Prop}
    (ht : ∀ i, ∃ b, test.run ⟨ts,i⟩ = .ok (b,⟨ts,i⟩))
    (hp : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    {xs} (h : (someItems test p).run ⟨ts,i⟩ = .ok (xs,u)) :
    u.tokens = ts ∧ xs ≠ [] ∧ Series Eq item i xs u.index := by
  unfold someItems at h
  obtain ⟨x,⟨tt,j⟩,hx,h⟩ := bind_inv h
  obtain ⟨he,hg⟩ := hp _ _ _ hx
  change tt = ts at he
  subst tt
  obtain ⟨ys,w,hw,h⟩ := bind_inv h
  have hr i b u (h : test.run ⟨ts,i⟩ = .ok (b,u)) :
      u.tokens = ts ∧ (if b then i = u.index else i = u.index) := by
    obtain ⟨_,he⟩ := ht i
    rw [he] at h
    cases h
    simp
  obtain ⟨he,hs,_⟩ := many_series (sep := Eq) hr hp hw
  cases h
  exact ⟨he,by simp,.cons rfl hg hs⟩

theorem covers_one {k s} (h : At ts i k s) (hk : k ≠ .eof) : Covers ts i (i+1) s :=
  ⟨by omega, _,_,_,_, h, h, hk, hk, rfl⟩

theorem covers_join {k l a b} (ha : Covers ts i j a) (hb : Covers ts k l b) (hj : j ≤ k) :
    Covers ts i l ⟨a.start,b.stop⟩ := by
  obtain ⟨hi,_,_,_,_,h1,_,hn,_,rfl⟩ := ha
  obtain ⟨hk,_,_,_,_,_,h2,_,hm,rfl⟩ := hb
  exact ⟨by omega, _,_,_,_,h1,h2,hn,hm,rfl⟩

theorem covers_extend {α sep item i j k s xs} (hs : Covers ts i j s)
    (h : Series (α := Located α) sep item j xs k)
    (hm : ∀ a b, sep a b → a ≤ b) (hc : ∀ a x b, item a x b → Covers ts a b x.span) :
    ∃ r, Covers ts i k ⟨s.start,r⟩ := by
  induction h generalizing s with
  | nil => exact ⟨s.stop,hs⟩
  | cons ht hx _ ih =>
    have h := ih (covers_join hs (hc _ _ _ hx) (hm _ _ ht))
    exact h

theorem finish_cover {α} {s} (h : Covers ts i j s) (v : α) :
    (finish s.start v).run ⟨ts,j⟩ = .ok (⟨s,v⟩,⟨ts,j⟩) := by
  obtain ⟨hi,_,_,_,_,_,⟨g,hj⟩,_,_,rfl⟩ := h
  cases j with
  | zero => omega
  | succ j => exact finish_run v _ hj

theorem name_covers {x} (h : NameSyntax ts i x j) : Covers ts i j x.span := by
  cases h with
  | plain ht => exact covers_one ht (by simp)
  | infixName hl _ hr _ _ => exact ⟨by omega, _,_,_,_,hl,⟨_,hr⟩,by simp,by simp,rfl⟩

theorem nameStart_run (ts : Array Token) (i : Nat) :
    ∃ b, nameStart.run ⟨ts,i⟩ = .ok (b,⟨ts,i⟩) ∧ (b = true →
      (∃ x s, At ts i (.name x) s) ∨
      (∃ a op b, At ts i (.sym "(") a ∧ At ts (i+1) (.sym op) b ∧ (infixInfo op).isSome = true)) := by
  simp only [nameStart, run_bind_ok peek_run]
  cases he : ts[i]? with
  | none => exact ⟨false, rfl, by simp⟩
  | some t =>
    obtain ⟨k,s,g⟩ := t
    simp only [Option.getD_some]
    split
    · exact ⟨true, rfl, fun _ => .inl ⟨_,s,g,he⟩⟩
    · have h : (current 1).run ⟨ts,i⟩ = .ok (ts[i+1]?.getD ⟨.eof,default,.adjacent⟩, ⟨ts,i⟩) := rfl
      rw [run_bind_ok h]
      cases hf : ts[i+1]? with
      | none => exact ⟨false, rfl, by simp⟩
      | some t =>
        obtain ⟨k',s',g'⟩ := t
        simp only [Option.getD_some]
        split
        · exact ⟨_, rfl, fun h => .inr ⟨s,_,s',⟨g,he⟩,⟨g',hf⟩,h⟩⟩
        · exact ⟨false,rfl,by simp⟩
    · exact ⟨false, rfl, by simp⟩

theorem name_plain {x s} (h : At ts i (.name x) s) : Reads name ts i ⟨s,x⟩ (i+1) := by
  obtain ⟨_,he⟩ := h
  simp only [Reads, name, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run, he,
    Option.getD_some, pure_bind, run_bind_ok next_run, finish_run _ _ he]

theorem expect_yes {op} (h : SymbolAt ts i op) : Reads (expect op) ts i () (i+1) := by
  unfold Reads expect
  rw [run_bind_ok (accept_yes h)]
  rfl

theorem expect_sound {op x} (h : (expect op).run ⟨ts,i⟩ = .ok (x,u)) :
    u = ⟨ts,i+1⟩ ∧ SymbolAt ts i op := by
  by_cases hp : SymbolAt ts i op
  · rw [expect_yes hp] at h; cases h; exact ⟨rfl,hp⟩
  · rw [expect, run_bind_ok (accept_no hp)] at h; cases h

private theorem gap_beq (a b : Gap) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp +decide

theorem name_sound {x} (h : name.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ NameSyntax ts i x u.index := by
  obtain ⟨b,hb,hm⟩ := nameStart_run ts i
  cases b with
  | false =>
    simp only [name, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run] at h
    split at h
    · rename_i he
      simp only [nameStart, run_bind_ok peek_run, he] at hb
      cases hb
    · simp only [bind_assoc, run_bind_ok hb] at h
      cases h
  | true =>
    rcases hm rfl with ⟨y,s,ht⟩ | ⟨a,op,s,⟨g,ha⟩,⟨f,hs⟩,hi⟩
    · rw [name_plain ht] at h; cases h; exact ⟨rfl,.plain ht⟩
    · simp only [name, located, bind_assoc, run_bind_ok current_run, run_bind_ok peek_run,ha,
        Option.getD_some,run_bind_ok hb, ↓reduceIte, run_bind_ok (expect_yes ⟨_,g,ha⟩),
        hs,run_bind_ok next_run] at h
      obtain ⟨_,_,he,h⟩ := bind_inv h
      obtain ⟨rfl,r,e,hr⟩ := expect_sound he
      simp only [hr,Option.getD_some] at h
      split at h
      · rename_i gap
        simp only [pure_bind,finish_run _ _ hr] at h
        cases h
        refine ⟨rfl,.infixName ⟨g,ha⟩ hs hr hi ?_⟩
        simpa only [PrefixSpacing, Bool.or_eq_true, Bool.and_eq_true, gap_beq, and_assoc] using gap
      · cases h

theorem path_sound {x} (h : path.run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ PathSyntax ts i x u.index := by
  unfold path at h
  obtain ⟨y,⟨tt,j⟩,hy,h⟩ := bind_inv h
  obtain ⟨he,hy⟩ := name_sound hy
  change tt = ts at he
  subst tt
  obtain ⟨ys,w,hw,h⟩ := bind_inv h
  obtain ⟨ht,hg,_⟩ := many_series (accept_separator ".") (fun _ _ _ => name_sound) hw
  cases h
  exact ⟨ht,j,hy,hg⟩

theorem path_covers {x} (h : PathSyntax ts i x j) :
    ∃ r, Covers ts i j ⟨x.root.span.start,r⟩ := by
  obtain ⟨k,hx,hs⟩ := h
  exact covers_extend (name_covers hx) hs (fun _ _ e => by rw [e.2]; omega)
    (fun _ _ _ => name_covers)

end Silmaril.Proofs.Logic.Lem.Surface.Parser
