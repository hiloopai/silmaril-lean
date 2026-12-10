module

public import Silmaril.Logic.Lem.Surface.Parser.Grammar.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs

public section

namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {op : String}

private theorem sym_test (k : Kind) (x : String) : (k == .sym x) = true ↔ k = .sym x := by
  cases k <;> simp [BEq.beq, instBEqKind.beq]

theorem run_bind_ok {α β} {s u : Cursor} {p : P α} {x : α} {f : α → P β}
    (h : p.run s = .ok (x,u)) : (p >>= f).run s = (f x).run u := by
  rw [StateT.run_bind, h]; rfl

private theorem atSym_run :
    (atSym op).run ⟨ts,i⟩ = .ok (((ts[i]?.getD ⟨.eof,default,.adjacent⟩).kind == .sym op),⟨ts,i⟩) :=
  rfl

theorem accept_yes (h : SymbolAt ts i op) :
    (accept op).run ⟨ts,i⟩ = .ok (true,⟨ts,i+1⟩) := by
  obtain ⟨s,g,he⟩ := h
  unfold accept
  rw [run_bind_ok atSym_run]
  simp [he, sym_test]; rfl

theorem accept_no (h : ¬ SymbolAt ts i op) :
    (accept op).run ⟨ts,i⟩ = .ok (false,⟨ts,i⟩) := by
  have hn : ((ts[i]?.getD ⟨.eof,default,.adjacent⟩).kind == .sym op) ≠ true := by
    rw [ne_eq, sym_test]
    cases he : ts[i]? with
    | none => simp
    | some t =>
      obtain ⟨k,s,g⟩ := t
      intro hk
      change k = _ at hk
      exact h ⟨s,g,hk ▸ he⟩
  unfold accept
  rw [run_bind_ok atSym_run]
  simp only [hn]; rfl

variable {α : Type} {p : P (Located α)} {make : Located α → Located α → α}
variable {item : Nat → Located α → Nat → Prop}

private def reduce (make : Located α → Located α → α) (x : Located α) : List (Located α) → Located α
  | [] => x
  | y :: ys => join make x (reduce make y ys)

private theorem reduce_rev (x : Located α) (xs) (last rev)
    (h : (x :: xs).reverse = last :: rev) :
    rev.foldl (fun r l => join make l r) last = reduce make x xs := by
  induction xs generalizing x rev with
  | nil => simp at h; simp [h.1, h.2, reduce]
  | cons y ys ih =>
    cases he : (y :: ys).reverse with
    | nil => simp at he
    | cons z zs =>
      rw [List.reverse_cons, he] at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      simp [reduce, List.foldl_append, ih y _ he]

private theorem chain_run (s : Cursor) :
    (chainRight p op make).run s = do
      let (x,u) ← p.run s
      let (xs,v) ← (manyLoop (accept op) p [] (u.tokens.size-u.index)).run u
      return (reduce make x xs, v) := by
  simp only [chainRight, many, StateT.run_bind]
  cases p.run s with
  | error => rfl
  | ok v =>
    obtain ⟨x,u⟩ := v
    simp only [Except.bind, bind, show remaining.run u = .ok (u.tokens.size-u.index,u) from rfl]
    cases (manyLoop (accept op) p [] (u.tokens.size-u.index)).run u with
    | error => rfl
    | ok v =>
      obtain ⟨xs,w⟩ := v
      dsimp only
      cases he : (x :: xs).reverse with
      | nil => simp at he
      | cons z zs =>
        change Except.ok (zs.foldl (fun r l => join make l r) z, w) = _
        rw [reduce_rev x xs _ _ he]
        rfl

private theorem loop_yes (h : SymbolAt ts i op) (acc : List (Located α)) (n : Nat) :
    (manyLoop (accept op) p acc (n+1)).run ⟨ts,i⟩ = (do
      let (x,u) ← p.run ⟨ts,i+1⟩
      (manyLoop (accept op) p (x::acc) n).run u) := by
  rw [manyLoop, run_bind_ok (accept_yes h)]
  rfl

private theorem loop_no (h : ¬ SymbolAt ts i op) (acc : List (Located α)) (n : Nat) :
    (manyLoop (accept op) p acc (n+1)).run ⟨ts,i⟩ = .ok (acc.reverse, ⟨ts,i⟩) := by
  rw [manyLoop, run_bind_ok (accept_no h)]
  rfl

private theorem loop_sound
    (hs : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    (n : Nat) (acc : List (Located α)) {x ys u} (hx : item i x j)
    (h : (manyLoop (accept op) p acc n).run ⟨ts,j⟩ = .ok (ys,u)) :
    ∃ xs, ys = acc.reverse ++ xs ∧ u.tokens = ts ∧
      RightChain ts item op make i (reduce make x xs) u.index ∧ ¬ SymbolAt ts u.index op := by
  induction n generalizing acc i x j with
  | zero => rw [manyLoop] at h; cases h
  | succ n ih =>
    by_cases hj : SymbolAt ts j op
    · rw [loop_yes hj] at h
      cases he : p.run ⟨ts,j+1⟩ with
      | error => rw [he] at h; cases h
      | ok pair =>
        obtain ⟨y,tt,k⟩ := pair
        obtain ⟨rfl,hy⟩ := hs _ _ _ he
        rw [he] at h
        obtain ⟨xs,heq,ht,hr,hf⟩ := ih (y::acc) hy h
        exact ⟨y :: xs, by simp [heq], ht, .more hx hj hr, hf⟩
    · rw [loop_no hj] at h
      cases h
      exact ⟨[], by simp, rfl, .one hx, hj⟩

theorem chainRight_sound
    (hs : ∀ i x u, p.run ⟨ts,i⟩ = .ok (x,u) → u.tokens = ts ∧ item i x u.index)
    {x u} (h : (chainRight p op make).run ⟨ts,i⟩ = .ok (x,u)) :
    u.tokens = ts ∧ RightChain ts item op make i x u.index ∧ ¬ SymbolAt ts u.index op := by
  rw [chain_run] at h
  cases he : p.run ⟨ts,i⟩ with
  | error => rw [he] at h; cases h
  | ok pair =>
    obtain ⟨y,tt,j⟩ := pair
    obtain ⟨ht,hy⟩ := hs _ _ _ he
    change tt = ts at ht
    subst tt
    simp only [he, bind, Except.bind] at h
    cases hys : (manyLoop (accept op) p [] (ts.size-j)).run ⟨ts,j⟩ with
    | error => rw [hys] at h; cases h
    | ok v =>
      obtain ⟨ys,w⟩ := v
      rw [hys] at h
      cases h
      obtain ⟨xs, rfl, hu⟩ := loop_sound (make := make) hs _ _ hy hys
      exact hu

private theorem loop_complete
    (hs : ∀ i x j, item i x j → i < j ∧ Reads p ts i x j)
    {x} (h : RightChain ts item op make i x j) (hj : ¬ SymbolAt ts j op) :
    ∃ y k ys, i < k ∧ k ≤ j ∧ Reads p ts i y k ∧ reduce make y ys = x ∧
      ∀ acc n, j - k < n → (manyLoop (accept op) p acc n).run ⟨ts,k⟩ =
        .ok (acc.reverse ++ ys, ⟨ts,j⟩) := by
  induction h with
  | one hx =>
    obtain ⟨hi,hx⟩ := hs _ _ _ hx
    refine ⟨_, _, [], hi, Nat.le_refl _, hx, rfl, ?_⟩
    intro acc n hn
    cases n with
    | zero => omega
    | succ n => simpa using loop_no (p := p) hj acc n
  | more hx hop _ ih =>
    obtain ⟨hi,hx⟩ := hs _ _ _ hx
    obtain ⟨y,k,ys,hk,hj',hy,hr,hloop⟩ := ih hj
    refine ⟨_, _, y::ys, hi, by omega, hx, by simp [reduce, hr], ?_⟩
    intro acc n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [loop_yes hop, hy]
      simpa [bind, Except.bind] using hloop (y::acc) n (by omega)

theorem chainRight_complete
    (hs : ∀ i x j, item i x j → i < j ∧ Reads p ts i x j)
    {x} (h : RightChain ts item op make i x j) (hj : j < ts.size) (hf : ¬ SymbolAt ts j op) :
    Reads (chainRight p op make) ts i x j := by
  obtain ⟨y,k,ys,_,hk,hy,hr,hloop⟩ := loop_complete hs h hf
  unfold Reads
  rw [chain_run, hy]
  simp only [bind, Except.bind, hloop [] (ts.size-k) (by omega), List.reverse_nil,
    List.nil_append, hr]
  rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
