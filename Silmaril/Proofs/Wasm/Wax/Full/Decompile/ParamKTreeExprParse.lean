module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoop
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: production precedence climbing on rendered constant trees with direct calls

This follows `CTreeExprParse`, on the shared loop `ExprLoop`. A tree printed at level `p` splits
into a primary and tail items. The primary is one of:
* a parameter;
* a constant leaf;
* a subtree parenthesized at its level;
* a constant rotation receiver;
* the **callee** `f_j` of a direct call.

A call `f_j(a, b)` is that callee followed by the shared loop's multi-argument item
`.callL a [b]`, read by production `argList` through `ArgListParse.argList_seq`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeExprParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse
  (StopsAbove stopsAbove_binTok stopsAbove_of frun_expr_unfold)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

variable {t : Silmaril.Wasm.IntType}

/-- The primary of a printed tree. -/
inductive Prim (t : Silmaril.Wasm.IntType) where
  | tree (c : KTree t) (q : Nat)
  | recv (b : BitVec t.width)
  | callee (j : Nat)

def Prim.kinds : Prim t → List Token
  | .tree c q => ktreeKinds q c
  | .recv b => recvKinds t b
  | .callee j => [.ident (Convert.funcName j)]

def Prim.wax : Prim t → Instr Loc
  | .tree c _ => c.wax
  | .recv b => litWax t b
  | .callee j => Convert.mk (.get (Convert.ident (Convert.funcName j)))

/-- Split a tree printed at `p` into a primary and tail items. -/
def split : Nat → KTree t → Prim t × List (Item (KTree t))
  | p, .param k => (.tree (.param k) p, [])
  | p, .lit b => (.tree (.lit b) p, [])
  | p, .bin o a b =>
    if binLvl o < p then (.tree (.bin o a b) p, []) else
    if isRot o then
      match a.lit? with
      | some c => (.recv c, [.getI (rotName o), .callI b])
      | none => let r := split Render.pPostfix a; (r.1, r.2 ++ [.getI (rotName o), .callI b])
    else let r := split (binLvl o) a; (r.1, r.2 ++ [.binI o b])
  | p, .call j a b =>
    if Render.pPostfix < p then (.tree (.call j a b) p, []) else (.callee j, [.callL a [b]])

theorem lit?_some {a : KTree t} {c : BitVec t.width} (h : a.lit? = some c) : a = .lit c := by
  cases a <;> simp_all [KTree.lit?]

theorem kinds_split : ∀ (p : Nat) (e : KTree t),
    ktreeKinds p e = (split p e).1.kinds ++ (split p e).2.flatMap (Item.kinds ktreeKinds)
  | p, .param k => by simp [split, Prim.kinds, ktreeKinds]
  | p, .lit b => by simp [split, Prim.kinds, ktreeKinds]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, Prim.kinds]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have ih := kinds_split (binLvl o) a
        rw [ktreeKinds]
        simp [h, hr, ih, Item.kinds]
      | true =>
        simp only [ite_true]
        cases ha : a.lit? with
        | some c =>
          simp [ktreeKinds, h, hr, ha, Prim.kinds, Item.kinds, Render.pAssign]
        | none =>
          have ih := kinds_split Render.pPostfix a
          simp only
          rw [ktreeKinds]
          simp [h, hr, ha, ih, Item.kinds, Render.pAssign]
  | p, .call j a b => by
    unfold split
    by_cases h : Render.pPostfix < p
    · simp [h, Prim.kinds]
    · simp [h, ktreeKinds, Prim.kinds, Item.kinds, argsKinds, Render.pAssign]

theorem wax_split : ∀ (p : Nat) (e : KTree t),
    e.wax = (split p e).2.foldl (Item.apply KTree.wax) (split p e).1.wax
  | p, .param k => rfl
  | p, .lit b => rfl
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, Prim.wax]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.foldl_append]
        rw [← wax_split (binLvl o) a]
        cases o <;> simp_all [isRot] <;> rfl
      | true =>
        simp only [ite_true]
        cases ha : a.lit? with
        | some c =>
          rw [lit?_some ha]
          simp only [List.foldl_cons, List.foldl_nil, Prim.wax]
          cases o <;> simp_all [isRot] <;> rfl
        | none =>
          simp only [List.foldl_append]
          rw [← wax_split Render.pPostfix a]
          cases o <;> simp_all [isRot] <;> rfl
  | p, .call j a b => by
    unfold split
    by_cases h : Render.pPostfix < p
    · simp [h, Prim.wax]
    · simp [h, Prim.wax, Item.apply, KTree.wax]

/-! ## Heads -/

/-- The tokens a printed tree can start with. -/
def HeadOk (t0 : Token) : Prop :=
  t0 = .lparen ∨ t0 = .minus ∨ (∃ s, t0 = .int s) ∨ ∃ x, t0 = .ident x

theorem leafKinds_head (q : Nat) (b : BitVec t.width) :
    ∃ t0 r, leafKinds t q b = t0 :: r ∧ HeadOk t0 := by
  cases t with
  | i32 =>
    simp only [leafKinds, signedKinds]
    split <;> split <;> simp [HeadOk]
  | i64 => exact ⟨_, _, rfl, Or.inl rfl⟩

theorem recvKinds_head (b : BitVec t.width) : ∃ r, recvKinds t b = .lparen :: r := by
  cases t with
  | i32 => exact ⟨_, rfl⟩
  | i64 => exact ⟨_, rfl⟩

theorem kinds_head? : ∀ (p : Nat) (c : KTree t),
    ∃ t0, (ktreeKinds p c).head? = some t0 ∧ HeadOk t0
  | _, .param k => ⟨_, rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))⟩
  | p, .lit b => by
    obtain ⟨t0, r, h, ht⟩ := leafKinds_head (t := t) p b
    exact ⟨t0, by simp [ktreeKinds, h], ht⟩
  | p, .bin o a b => by
    by_cases h1 : binLvl o < p
    · exact ⟨_, by simp [ktreeKinds, h1], Or.inl rfl⟩
    · cases hr : isRot o with
      | true =>
        cases ha : a.lit? with
        | some c =>
          obtain ⟨r, hr'⟩ := recvKinds_head c
          exact ⟨_, by simp [ktreeKinds, h1, hr, ha, hr'], Or.inl rfl⟩
        | none =>
          obtain ⟨t0, h, ht⟩ := kinds_head? Render.pPostfix a
          exact ⟨t0, by simp [ktreeKinds, h1, hr, ha, List.head?_append, h], ht⟩
      | false =>
        obtain ⟨t0, h, ht⟩ := kinds_head? (binLvl o) a
        exact ⟨t0, by simp [ktreeKinds, h1, hr, List.head?_append, h], ht⟩
  | p, .call j a b => by
    by_cases h1 : Render.pPostfix < p
    · exact ⟨_, by simp [ktreeKinds, h1], Or.inl rfl⟩
    · exact ⟨.ident (Convert.funcName j), by simp [ktreeKinds, h1],
        Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))⟩

theorem kinds_head (p : Nat) (c : KTree t) : ∃ t0 r, ktreeKinds p c = t0 :: r ∧ HeadOk t0 := by
  obtain ⟨t0, h, ht⟩ := kinds_head? p c
  cases hk : ktreeKinds p c with
  | nil => simp [hk] at h
  | cons y ys => simp [hk] at h; exact ⟨y, ys, rfl, h ▸ ht⟩

theorem binTok_ne_colon (o : Silmaril.Wasm.IntBinOp) : binTok o ≠ .colon := by
  cases o <;> (try rename_i s; cases s) <;> simp [binTok]

theorem headOk_ne_colon {t0 : Token} (h : HeadOk t0) : t0 ≠ .colon := by
  rcases h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- A printed tree's second token, if any, is never `:`. -/
theorem second_ne_colon : ∀ (p : Nat) (c : KTree t) (t0 : Token) (rest : List Token),
    ktreeKinds p c = t0 :: rest → rest.head? ≠ some .colon
  | _, .param k, t0, rest, h => by
    simp [ktreeKinds] at h; obtain ⟨-, h2⟩ := h; subst h2; simp
  | p, .lit b, t0, rest, h => by
    cases t with
    | i32 =>
      simp only [ktreeKinds, leafKinds, signedKinds] at h
      split at h <;> split at h <;> simp at h <;> (obtain ⟨-, h2⟩ := h; subst h2; simp)
    | i64 =>
      simp only [ktreeKinds, leafKinds, signedKinds] at h
      split at h <;> simp at h <;> (obtain ⟨-, h2⟩ := h; subst h2; simp)
  | p, .bin o a b, t0, rest, h => by
    by_cases h1 : binLvl o < p
    · simp only [ktreeKinds, h1, ite_true, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases hr : isRot o with
      | true =>
        cases ha : a.lit? with
        | some c =>
          obtain ⟨r, hr'⟩ := recvKinds_head c
          simp [hr']
        | none =>
          obtain ⟨t1, r, h0, ht⟩ := kinds_head Render.pPostfix a
          simp [h0, headOk_ne_colon ht]
      | false =>
        obtain ⟨t1, r, h0, ht⟩ := kinds_head (binLvl o) a
        simp [h0, headOk_ne_colon ht]
    · cases hr : isRot o with
      | true =>
        cases ha : a.lit? with
        | some c =>
          simp only [ktreeKinds, h1, hr, ha, ite_true, ite_false] at h
          cases t with
          | i32 =>
            simp only [recvKinds, signedKinds] at h
            split at h <;> simp at h <;> (obtain ⟨-, h2⟩ := h; subst h2; simp)
          | i64 =>
            simp only [recvKinds, leafKinds, signedKinds] at h
            split at h <;> simp at h <;> (obtain ⟨-, h2⟩ := h; subst h2; simp)
        | none =>
          simp only [ktreeKinds, h1, hr, ha, ite_true, ite_false] at h
          obtain ⟨t1, r, h0, -⟩ := kinds_head Render.pPostfix a
          rw [h0] at h
          simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases r with
          | nil => simp
          | cons y ys =>
            have := second_ne_colon Render.pPostfix a _ (y :: ys) h0
            simpa using this
      | false =>
        simp only [ktreeKinds, h1, hr, ite_false, Bool.false_eq_true] at h
        obtain ⟨t1, r, h0, -⟩ := kinds_head (binLvl o) a
        rw [h0] at h
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases r with
        | nil => simpa using binTok_ne_colon o
        | cons y ys =>
          have := second_ne_colon (binLvl o) a _ (y :: ys) h0
          simpa using this
  | p, .call j a b, t0, rest, h => by
    by_cases h1 : Render.pPostfix < p
    · simp only [ktreeKinds, h1, ite_true, List.cons.injEq] at h
      obtain ⟨-, h2⟩ := h; subst h2; simp
    · simp only [ktreeKinds, h1, ite_false, List.cons.injEq] at h
      obtain ⟨-, h2⟩ := h; subst h2; simp

theorem plainHead (p : Nat) (c : KTree t) : PlainHeadK (ktreeKinds p c) := by
  obtain ⟨t0, r, h0, hh⟩ := kinds_head p c
  refine ⟨t0, r, h0, ?_, second_ne_colon p c t0 r h0⟩
  rcases hh with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem kinds_two : ∀ b : KTree t, ktreeKinds 2 b = ktreeKinds 0 b
  | .param _ => rfl
  | .lit b => by
    cases t with
    | i32 => simp [ktreeKinds, leafKinds, leafParen]
    | i64 => rfl
  | .bin o a b => by
    have h1 : ¬ binLvl o < 2 := by cases o <;> simp [binLvl]
    simp [ktreeKinds, h1]
  | .call j a b => by simp [ktreeKinds, Render.pPostfix]

/-- A single argument, by `ArgListParse.argList_seq`. -/
theorem frun_argList_one {ts : Array LToken} {m i : Nat} {b : KTree t} {rest : List Token}
    {x : Instr Loc} {k : Kind} (hd : (KL ts).drop i = ktreeKinds 0 b ++ .rparen :: rest)
    (he : frun (expr ts m 0 false) i = .ok ((x, k), i + (ktreeKinds 0 b).length)) :
    frun (argList ts (m + 1)) i = .ok ([x], i + (ktreeKinds 0 b).length + 1) := by
  obtain ⟨t0, r0, h0, ht0, hr0⟩ := plainHead 0 b
  refine ArgListParse.argList_seq ⟨?_, by rw [h0]; simp, ⟨k, he⟩, ⟨rest, fdrop_add hd⟩⟩
  cases r0 with
  | nil => exact ⟨t0, .rparen, rest, by rw [hd, h0]; rfl, ht0, by simp⟩
  | cons y ys =>
    exact ⟨t0, y, ys ++ .rparen :: rest, by rw [hd, h0]; rfl, ht0, by simpa using hr0⟩

/-! ## Chains, primaries and sizes -/

theorem chain_split : ∀ (p : Nat) (e : KTree t) (u : Token), StopsAbove p u →
    ChainOk ktreeKinds p u (split p e).2
  | p, .param k, u, _ => trivial
  | p, .lit b, u, _ => trivial
  | p, .bin o a b, u, hu => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, ChainOk]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine chainOk_append ktreeKinds p u _ _ ?_ ?_
        · exact chainOk_mono ktreeKinds (by omega) _ _
            (chain_split (binLvl o) a _ (stopsAbove_binTok o hr))
        · exact ⟨by omega, hr, hu (binLvl o) (by omega) (binLvl_le o hr), trivial⟩
      | true =>
        simp only [ite_true]
        have h13 : binLvl o = 13 := by cases o <;> simp_all [isRot, binLvl]
        cases ha : a.lit? with
        | some c => exact ⟨⟨b, [], rfl⟩, trivial⟩
        | none =>
          refine chainOk_append ktreeKinds p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
          exact chainOk_mono ktreeKinds (by simp [Render.pPostfix]; omega) _ _
            (chain_split Render.pPostfix a _
              (fun l hl hl' => by simp [Render.pPostfix] at hl; omega))
  | p, .call j a b, u, _ => by
    unfold split
    by_cases h : Render.pPostfix < p
    · simp [h, ChainOk]
    · simp only [h, ite_false]
      refine ⟨fun c hc => ?_, trivial⟩
      exact plainHead 0 c

theorem ksize_pos : ∀ e : KTree t, 1 ≤ e.ksize
  | .param _ => le_refl _
  | .lit _ => le_refl _
  | .bin _ a b => by simp [KTree.ksize]
  | .call _ a b => by simp [KTree.ksize]

/-- A subtree printed in parentheses at level `q`. -/
def ParenAt (c : KTree t) (q : Nat) : Prop :=
  (∃ o a b, c = .bin o a b ∧ binLvl o < q) ∨
    (∃ j a b, c = .call j a b ∧ Render.pPostfix < q)

theorem kinds_parenAt {c : KTree t} {q : Nat} (h : ParenAt c q) :
    ktreeKinds q c = .lparen :: (ktreeKinds 0 c ++ [.rparen]) := by
  rcases h with ⟨o, a, b, rfl, hl⟩ | ⟨j, a, b, rfl, hl⟩
  · have h0 : ¬ binLvl o < 0 := by omega
    simp only [ktreeKinds, hl, h0, ite_true, ite_false]
  · have h0 : ¬ Render.pPostfix < 0 := by omega
    simp only [ktreeKinds, hl, h0, ite_true, ite_false]

theorem not_parenAt_zero (c : KTree t) : ¬ ParenAt c 0 := by
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> omega

theorem split_prim : ∀ (p : Nat) (e : KTree t),
    (∃ k q, (split p e).1 = .tree (.param k) q) ∨
      (∃ b q, (split p e).1 = .tree (.lit b) q) ∨
      (∃ c q, (split p e).1 = .tree c q ∧ ParenAt c q) ∨
      (∃ b, (split p e).1 = .recv b) ∨ (∃ j, (split p e).1 = .callee j)
  | p, .param k => Or.inl ⟨k, p, rfl⟩
  | p, .lit b => Or.inr (Or.inl ⟨b, p, rfl⟩)
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp only [h, ite_true]
      exact Or.inr (Or.inr (Or.inl ⟨_, p, rfl, Or.inl ⟨o, a, b, rfl, h⟩⟩))
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false => simp only [Bool.false_eq_true, ite_false]; exact split_prim _ a
      | true =>
        simp only [ite_true]
        cases ha : a.lit? with
        | some c => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
        | none => exact split_prim _ a
  | p, .call j a b => by
    unfold split
    by_cases h : Render.pPostfix < p
    · simp only [h, ite_true]
      exact Or.inr (Or.inr (Or.inl ⟨_, p, rfl, Or.inr ⟨j, a, b, rfl, h⟩⟩))
    · simp only [h, ite_false]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))

/-- A tree primary is the whole tree at the same level, or strictly smaller. -/
theorem split_tree_size : ∀ (p : Nat) (e : KTree t) (c : KTree t) (q : Nat),
    (split p e).1 = .tree c q → c.ksize < e.ksize ∨ (c = e ∧ q = p)
  | p, .param k, c, q, h => by
    simp [split] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨rfl, rfl⟩
  | p, .lit b, c, q, h => by
    simp [split] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨rfl, rfl⟩
  | p, .bin o a b, c, q, h => by
    unfold split at h
    by_cases hl : binLvl o < p
    · simp only [hl, ite_true, Prim.tree.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨rfl, rfl⟩
    · simp only [hl, ite_false] at h
      left
      have key : c.ksize ≤ a.ksize := by
        cases hr : isRot o with
        | false =>
          simp only [hr, Bool.false_eq_true, ite_false] at h
          rcases split_tree_size _ a c q h with h' | ⟨rfl, -⟩ <;> omega
        | true =>
          simp only [hr, ite_true] at h
          cases ha : a.lit? with
          | some c' => simp [ha] at h
          | none =>
            simp only [ha] at h
            rcases split_tree_size _ a c q h with h' | ⟨rfl, -⟩ <;> omega
      simp [KTree.ksize]; omega
  | p, .call j a b, c, q, h => by
    unfold split at h
    by_cases hl : Render.pPostfix < p
    · simp only [hl, ite_true, Prim.tree.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact Or.inr ⟨rfl, rfl⟩
    · simp [hl] at h

theorem split_items_size :
    ∀ (p : Nat) (e : KTree t), ∀ it ∈ (split p e).2, ∀ b ∈ it.trees,
    b.ksize < e.ksize
  | p, .param k => by simp [split]
  | p, .lit b => by simp [split]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      intro it hit c hc
      cases hr : isRot o with
      | false =>
        simp only [hr, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · have := split_items_size _ a it hit c hc
          simp [KTree.ksize]; omega
        · simp [Item.trees] at hc; subst hc; simp only [KTree.ksize]; omega
      | true =>
        simp only [hr, ite_true] at hit
        have hb : ∀ it, it = Item.getI (α := KTree t) (rotName o) ∨ it = Item.callI b →
            c ∈ it.trees → c.ksize < (KTree.bin o a b).ksize := by
          rintro it (rfl | rfl) hc
          · simp [Item.trees] at hc
          · simp [Item.trees] at hc; subst hc; simp only [KTree.ksize]; omega
        cases ha : a.lit? with
        | some c' =>
          simp only [ha, List.mem_cons, List.not_mem_nil, or_false] at hit
          exact hb it hit hc
        | none =>
          simp only [ha, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with hit | hit
          · have := split_items_size _ a it hit c hc
            simp [KTree.ksize]; omega
          · exact hb it hit hc
  | p, .call j a b => by
    unfold split
    by_cases h : Render.pPostfix < p
    · simp [h]
    · simp only [h, ite_false, List.mem_singleton]
      rintro it rfl c hc
      simp [Item.trees] at hc
      rcases hc with rfl | rfl <;> simp [KTree.ksize] <;> omega

theorem split_lit_nil : ∀ (p : Nat) (e : KTree t) (b : BitVec t.width) (q : Nat),
    (split p e).1 = .tree (.lit b) q → (split p e).2 = [] → e = .lit b
  | p, .param k, b, q, h, _ => by simp [split] at h
  | p, .lit b', b, q, h, _ => by simp [split] at h; rw [h.1]
  | p, .bin o a c, b, q, h, h2 => by
    unfold split at h h2
    by_cases hl : binLvl o < p
    · simp [hl] at h
    · cases hr : isRot o <;> cases ha : a.lit? <;> simp [hl, hr, ha] at h h2
  | p, .call j a c, b, q, h, h2 => by
    unfold split at h
    by_cases hl : Render.pPostfix < p <;> simp [hl] at h

/-- Behind a constant-leaf primary, the items start with an infix operator, if at all. -/
theorem split_lit_head : ∀ (p : Nat) (e : KTree t) (b : BitVec t.width) (q : Nat),
    (split p e).1 = .tree (.lit b) q →
      (split p e).2 = [] ∨ ∃ o b' rest, (split p e).2 = .binI o b' :: rest
  | p, .param k, b, q, h => by simp [split] at h
  | p, .lit b', b, q, h => Or.inl rfl
  | p, .bin o a c, b, q, h => by
    unfold split at h ⊢
    by_cases hl : binLvl o < p
    · simp [hl] at h
    · simp only [hl, ite_false] at h ⊢
      cases hr : isRot o with
      | false =>
        simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
        right
        rcases split_lit_head _ a b q h with h' | ⟨o', b', rest, h'⟩
        · exact ⟨o, c, [], by simp [h']⟩
        · exact ⟨o', b', rest ++ [.binI o c], by simp [h']⟩
      | true =>
        simp only [hr, ite_true] at h ⊢
        cases ha : a.lit? with
        | some c' => simp [ha] at h
        | none =>
          simp only [ha] at h ⊢
          right
          rcases split_lit_head _ a b q h with h' | ⟨o'', b'', rest, h'⟩
          · have := split_lit_nil _ a b q h h'
            subst this; simp [KTree.lit?] at ha
          · exact ⟨o'', b'', rest ++ [.getI (rotName o), .callI c], by simp [h']⟩
  | p, .call j a c, b, q, h => by
    unfold split at h
    by_cases hl : Render.pPostfix < p <;> simp [hl] at h

theorem flat_head (u : Token) (r : List Token) (items : List (Item (KTree t))) :
    items.flatMap (Item.kinds ktreeKinds) ++ u :: r =
      headTok ktreeKinds u items :: (items.flatMap (Item.kinds ktreeKinds) ++ u :: r).tail := by
  cases items with
  | nil => rfl
  | cons it its =>
    obtain ⟨t0, rr, ht⟩ := item_kinds_cons ktreeKinds it
    simp [headTok, ht]

theorem identEnd_head (p : Nat) (u : Token) (hu : Stops p u) :
    ∀ items : List (Item (KTree t)), IdentEnd (headTok ktreeKinds u items)
  | [] => by
    rcases hu with h | ⟨q, b, hq, _⟩
    · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [IdentEnd, headTok]
    · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp [binOpOf?] at hq)
  | .binI o b :: _ => by
    simp only [headTok, Item.kinds, List.headD_cons]
    cases o <;> (rename_i s; cases s) <;> simp [IdentEnd, binTok]
  | .getI _ :: _ => by simp [headTok, Item.kinds, IdentEnd]
  | .callI _ :: _ => by simp [headTok, Item.kinds, IdentEnd]
  | .callL _ _ :: _ => by simp [headTok, Item.kinds, IdentEnd]

/-! ## The precedence theorem -/

theorem frun_expr_ktree {ts : Array LToken} :
    ∀ (m : Nat) (e : KTree t), e.ksize ≤ m →
    ∀ (n p : Nat) (u : Token) (r : List Token) (i : Nat), p ≤ 13 →
      (KL ts).drop i = ktreeKinds p e ++ u :: r → Stops p u →
      ∃ x k, frun (expr ts (n + 16 * m + 16) p false) i =
          .ok ((x, k), i + (ktreeKinds p e).length) ∧
        relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call)
  | 0, e, hs, _, _, _, _, _, _, _, _ => absurd hs (by have := ksize_pos e; omega)
  | m + 1, e, hs, n, p, u, r, i, hp13, h, hu => by
    have IH := frun_expr_ktree (ts := ts) m
    -- the unparenthesized case, at any level where `e` needs no parentheses
    have U : ∀ n' p' u' r' i', p' ≤ 13 → (KL ts).drop i' = ktreeKinds p' e ++ u' :: r' →
        Stops p' u' → ¬ ParenAt e p' →
        ∃ x k, frun (expr ts (n' + 16 * (m + 1) + 8) p' false) i' =
            .ok ((x, k), i' + (ktreeKinds p' e).length) ∧ relocInstr Loc.dummy x = e.wax ∧
            (k = .plain ∨ k = .call) := by
      intro n' p' u' r' i' hp' h' hu' hnp
      have hk := kinds_split p' e
      have hw := wax_split p' e
      have hch := chain_split p' e u' (stopsAbove_of p' u' hu')
      have hG : ∀ it ∈ (split p' e).2, ∀ b ∈ it.trees, b.ksize ≤ m := by
        intro it hit b hb
        have := split_items_size p' e it hit b hb
        omega
      have hd : (KL ts).drop i' = (split p' e).1.kinds ++
          ((split p' e).2.flatMap (Item.kinds ktreeKinds) ++ u' :: r') := by rw [h', hk]; simp
      have hd2 : (KL ts).drop i' = (split p' e).1.kinds ++ headTok ktreeKinds u' (split p' e).2 ::
          ((split p' e).2.flatMap (Item.kinds ktreeKinds) ++ u' :: r').tail := by
        rw [hd]; congr 1; exact flat_head _ _ _
      obtain ⟨s0, hs0⟩ := frun_startPos ts i'
      have hfuel : n' + 16 * (m + 1) + 8 = (n' + 16 * m + 22) + 1 + 1 := by omega
      have hIH : ∀ b : KTree t, b.ksize ≤ m → ∀ c p'' v rest j, p'' ≤ 13 →
          (KL ts).drop j = ktreeKinds p'' b ++ v :: rest →
          Stops p'' v → ∃ x k, frun (expr ts (n' + 16 * m + 21 + c) p'' false) j =
            .ok ((x, k), j + (ktreeKinds p'' b).length) ∧ relocInstr Loc.dummy x = b.wax ∧
            (k = .plain ∨ k = .call) := by
        intro b hb c p'' v rest j hp'' hj hv
        have := IH b hb (n' + 5 + c) p'' v rest j hp'' hj hv
        rwa [show n' + 5 + c + 16 * m + 16 = n' + 16 * m + 21 + c by omega] at this
      -- the primary
      obtain ⟨lhs, hop, hlw⟩ : ∃ lhs, frun (operand ts (n' + 16 * m + 22 + 1)) i' =
          .ok ((lhs, .plain), i' + ((split p' e).1.kinds).length) ∧
          relocInstr Loc.dummy lhs = (split p' e).1.wax := by
        rcases split_prim p' e with ⟨kk, q, hpk⟩ | ⟨b, q, hpk⟩ | ⟨c, q, hpk, hpar⟩ |
            ⟨b, hpk⟩ | ⟨j, hpk⟩
        · rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, ktreeKinds, List.cons_append, List.nil_append] at hd2 ⊢
          obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 16 * m + 22) hd2
            (identEnd_head p' u' hu' _)
          exact ⟨_, hl, rfl⟩
        · have hstop :
              leafParen t q b = false → Stops 13 (headTok ktreeKinds u' (split p' e).2) := by
            intro _
            rcases split_lit_head p' e b q hpk with he | ⟨o, b', rest, he⟩
            · rw [he]; exact CTreeLeafParse.stops_mono hp' hu'
            · have hc := hch
              rw [he] at hc
              obtain ⟨-, hr, -, -⟩ := hc
              rw [he]
              simp only [headTok, Item.kinds, List.headD_cons]
              exact Or.inr ⟨binLvl o, bop o, binOpOf_binTok o hr,
                by have := binLvl_le o hr; omega⟩
          rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, ktreeKinds] at hd2 ⊢
          obtain ⟨x, hx, hxw⟩ := CTreeLeafParse.operand_leafKinds t q b
            (n := n' + 16 * m + 17) hd2 hstop
          exact ⟨x, hx, by simpa [Prim.wax, KTree.wax] using hxw⟩
        · have hsz : c.ksize ≤ m := by
            rcases split_tree_size p' e c q hpk with h2 | ⟨rfl, rfl⟩
            · omega
            · exact absurd hpar hnp
          rw [hpk] at hd ⊢
          simp only [Prim.kinds, Prim.wax] at hd ⊢
          rw [kinds_parenAt hpar] at hd ⊢
          have hin : (KL ts).drop (i' + 1) = ktreeKinds 0 c ++ .rparen ::
              ((split p' e).2.flatMap (Item.kinds ktreeKinds) ++ u' :: r') := by
            rw [fdrop_succ hd]; simp
          obtain ⟨x, kx, hx, hxw, _⟩ := IH _ hsz (n' + 6) 0 .rparen _ (i' + 1) (by omega) hin
            (Or.inl (by simp))
          rw [show n' + 6 + 16 * m + 16 = n' + 16 * m + 22 by omega] at hx
          refine ⟨x, ?_, hxw⟩
          rw [CTreeLeafParse.operand_paren_any (r₀ := ktreeKinds 0 c ++ .rparen ::
              ((split p' e).2.flatMap (Item.kinds ktreeKinds) ++ u' :: r')) (by rw [hd]; simp) hx
            (fdrop_add hin)]
          simp; omega
        · rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, Prim.wax] at hd2 ⊢
          obtain ⟨x, hx, hxw⟩ := CTreeRecvParse.operand_recvKinds (n := n' + 16 * m + 17) hd2
          exact ⟨x, hx, hxw⟩
        · rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, List.cons_append, List.nil_append] at hd2 ⊢
          obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 16 * m + 22) hd2
            (identEnd_head p' u' hu' _)
          exact ⟨_, hl, rfl⟩
      -- the operator loop
      obtain ⟨x, k', hx, hxw, hk'⟩ := frun_exprTail_items ktreeKinds KTree.wax kinds_two
        (fun hd he => frun_argList_one hd he) (fun b => b.ksize ≤ m)
        (n' + 16 * m + 21) hIH p' s0 lhs .plain (split p' e).2 u' r' _ (fdrop_add hd) hch hu' hG
        (Or.inl rfl)
      refine ⟨x, k', ?_, by rw [hxw, hlw, hw], hk'⟩
      rw [hfuel, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n' + 16 * m + 22 + 1 = n' + 16 * m + 21 + 1 + 1 by omega, hx, hk]
      simp [Nat.add_assoc]
    -- the general case
    by_cases hp : ParenAt e p
    · rw [kinds_parenAt hp] at h ⊢
      have h' : (KL ts).drop i = .lparen :: (ktreeKinds 0 e ++ .rparen :: u :: r) := by
        rw [h]; simp
      have hin : (KL ts).drop (i + 1) = ktreeKinds 0 e ++ .rparen :: u :: r := fdrop_succ h'
      obtain ⟨x, kx, hx, hxw, _⟩ := U (n + 6) 0 .rparen (u :: r) (i + 1) (by omega) hin
        (Or.inl (by simp)) (not_parenAt_zero e)
      rw [show n + 6 + 16 * (m + 1) + 8 = n + 16 * m + 30 by omega] at hx
      have hj := fdrop_add hin
      have hop := CTreeLeafParse.operand_paren_any (n := n + 16 * m + 30) h' hx hj
      obtain ⟨s0, hs0⟩ := frun_startPos ts i
      have hend : (KL ts).drop (i + 1 + (ktreeKinds 0 e).length + 1) =
          ([] : List (Item (KTree t))).flatMap (Item.kinds ktreeKinds) ++ u :: r := by
        simpa using fdrop_succ hj
      obtain ⟨y, ky, hy, hyw, hky⟩ := frun_exprTail_items ktreeKinds KTree.wax kinds_two
        (fun hd he => frun_argList_one hd he) (fun _ => False) (n + 16 * m + 29)
        (fun b hb => hb.elim) p s0 x .plain [] u r _ hend trivial hu (by simp) (Or.inl rfl)
      refine ⟨y, ky, ?_, by rw [hyw]; simpa using hxw, hky⟩
      rw [show n + 16 * (m + 1) + 16 = (n + 16 * m + 30) + 1 + 1 by omega, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n + 16 * m + 30 + 1 = n + 16 * m + 29 + 1 + 1 by omega, hy]
      simp; omega
    · obtain ⟨x, k, hx, hxw, hk⟩ := U (n + 8) p u r i hp13 h hu hp
      exact ⟨x, k, by rwa [show n + 8 + 16 * (m + 1) + 8 = n + 16 * (m + 1) + 16 by omega] at hx,
        hxw, hk⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeExprParse
