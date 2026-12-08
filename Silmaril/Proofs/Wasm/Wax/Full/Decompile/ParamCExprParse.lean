module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprTailNil
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.Thms
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: production `expr` reads expressions composing operators and calls

An expression printed at level `p` splits into a primary and operator items (`split`), as in
`EBlockParse`. The primary is a name `x_k`, a callee name `f_j`, or a parenthesized operator
node, or an empty call `f_j()`. A call `f_j(a, …)` is the primary `f_j` followed by one
`Item.callL` item whose arguments are expressions. An empty-call primary is read as the name
`f_j` and the loop's first step over `( )` (`ExprTailNil.frun_exprTail_nil_items`). The
operator loop `ExprTailKind.frun_exprTail_items_any` reads the items, with the claim itself
for every operand and argument. `frun_c` proves the claim by strong induction on size, with
explicit fuel.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse
  (StopsAbove stopsAbove_binTok stopsAbove_of frun_expr_unfold)
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse

/-- The kinds as a family indexed by level. -/
abbrev K : Nat → CExpr → List Token := fun p e => e.kinds p

/-! ## Sizes, argument lists -/

theorem size_pos : ∀ e : CExpr, 1 ≤ e.size
  | .var _ => by simp [CExpr.size]
  | .fn _ => by simp [CExpr.size]
  | .bin _ _ _ => by simp [CExpr.size]
  | .call _ _ _ => by simp [CExpr.size]
  | .nil _ => by simp [CExpr.size]
  | .lit _ _ => by simp [CExpr.size]

theorem mem_size_lt : ∀ (as : List CExpr), ∀ b ∈ as, b.size ≤ CExpr.listSize as
  | [], _, hb => by simp at hb
  | a :: r, b, hb => by
    have ih := mem_size_lt r
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp [CExpr.listSize]
    · have := ih b hb; simp [CExpr.listSize]; omega

theorem argsKinds_eq : ∀ (a : CExpr) (as : List CExpr),
    argsKinds K a as = a.kinds 2 ++ CExpr.tailKinds as
  | a, [] => by simp [argsKinds, CExpr.tailKinds]
  | a, b :: r => by
    rw [argsKinds, argsKinds_eq b r]
    simp [CExpr.tailKinds]

theorem waxs_eq : ∀ as : List CExpr, CExpr.waxs as = as.map CExpr.wax
  | [] => rfl
  | a :: r => by simp [CExpr.waxs, waxs_eq r]

theorem binLvl_ge (o : IntBinOp) : 5 ≤ binLvl o := by cases o <;> simp [binLvl]

theorem kinds_low : ∀ (e : CExpr) (p : Nat), p ≤ 5 → e.kinds p = e.kinds 0
  | .var _, _, _ => rfl
  | .fn _, _, _ => rfl
  | .call _ _ _, _, _ => rfl
  | .nil _, _, _ => rfl
  | .lit t b, p, hp => by
    have h1 : ¬ 13 < p := by omega
    have h0 : ¬ 13 < 0 := by omega
    simp only [CExpr.kinds, h1, h0, ite_false]
    cases t <;> simp [LexInt.leafKinds, LexInt.leafParen]
    omega
  | .bin o a b, p, hp => by
    have h1 : ¬ binLvl o < p := by have := binLvl_ge o; omega
    have h0 : ¬ binLvl o < 0 := by omega
    simp only [CExpr.kinds, h1, h0, ite_false]

theorem kinds_two (b : CExpr) : K 2 b = K 0 b := kinds_low b 2 (by omega)

/-! ## Splitting an expression into a primary and items -/

/-- The level of an operator's left operand: the receiver level for a rotation. -/
def alvl (o : IntBinOp) (a : CExpr) : Nat := if isRot o then a.rlvl else binLvl o

/-- Split an expression printed at `p` into a primary (printed at the returned level) and
items. -/
def split : Nat → CExpr → CExpr × Nat × List (Item CExpr)
  | p, .var k => (.var k, p, [])
  | p, .fn j => (.fn j, p, [])
  | p, .call j a as => (.fn j, p, [.callL a as])
  | p, .nil j => (.nil j, p, [])
  | p, .lit t b => (.lit t b, p, [])
  | p, .bin o a b =>
    if binLvl o < p then (.bin o a b, p, []) else
    let r := split (alvl o a) a
    (r.1, r.2.1, r.2.2 ++ (if isRot o then [.getI (rotName o), .callI b] else [.binI o b]))

theorem kinds_split : ∀ (p : Nat) (e : CExpr),
    e.kinds p = (split p e).1.kinds (split p e).2.1 ++ (split p e).2.2.flatMap (Item.kinds K)
  | p, .var k => by simp [split]
  | p, .fn j => by simp [split]
  | p, .nil j => by simp [split]
  | p, .lit t b => by simp [split]
  | p, .call j a as => by
    simp [split, CExpr.kinds, Item.kinds, argsKinds_eq]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      rw [CExpr.kinds]
      have ih := kinds_split (alvl o a) a
      cases o <;> simp_all [alvl, isRot, binLvl, Item.kinds]

theorem wax_split : ∀ (p : Nat) (e : CExpr),
    e.wax = (split p e).2.2.foldl (Item.apply CExpr.wax) ((split p e).1.wax)
  | p, .var k => rfl
  | p, .fn j => rfl
  | p, .nil j => rfl
  | p, .lit t b => rfl
  | p, .call j a as => by
    simp [split, CExpr.wax, Item.apply, waxs_eq]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false, List.foldl_append]
      rw [← wax_split (alvl o a) a]
      cases o <;> rfl

theorem split_size : ∀ (p : Nat) (e : CExpr), (split p e).1.size ≤ e.size
  | p, .var k => le_refl _
  | p, .fn j => le_refl _
  | p, .nil j => le_refl _
  | p, .lit t b => le_refl _
  | p, .call j a as => by simp [split, CExpr.size]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      have := split_size (alvl o a) a
      simp [CExpr.size]; omega

theorem split_size_lt (p : Nat) (o : IntBinOp) (a b : CExpr) (h : ¬ binLvl o < p) :
    (split p (.bin o a b)).1.size < (CExpr.bin o a b).size := by
  unfold split
  simp only [h, ite_false]
  have := split_size (alvl o a) a
  simp [CExpr.size]; omega

/-- What the operator loop needs of each operand or argument. -/
def Right (m : Nat) (b : CExpr) : Prop := b.size ≤ m

theorem split_items : ∀ (p : Nat) (e : CExpr), ∀ it ∈ (split p e).2.2,
    ∀ b ∈ it.trees, b.size < e.size
  | p, .var k => by simp [split]
  | p, .fn j => by simp [split]
  | p, .nil j => by simp [split]
  | p, .lit t b => by simp [split]
  | p, .call j a as => by
    simp only [split, List.mem_cons, List.not_mem_nil, or_false]
    rintro it rfl c hc
    simp only [Item.trees, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [CExpr.size]; omega
    · have := mem_size_lt as c hc; simp [CExpr.size]; omega
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      intro it hit c hc
      rw [List.mem_append] at hit
      rcases hit with hit | hit
      · have := split_items _ a it hit c hc
        simp [CExpr.size]; omega
      · split at hit <;> simp at hit <;> rcases hit with rfl | rfl <;>
          simp_all [Item.trees, CExpr.size] <;> omega

theorem split_prim : ∀ (p : Nat) (e : CExpr),
    (∃ k, (split p e).1 = .var k) ∨ (∃ j, (split p e).1 = .fn j) ∨
      (∃ o a b, (split p e).1 = .bin o a b ∧ binLvl o < (split p e).2.1) ∨
      (∃ j, (split p e).1 = .nil j) ∨ (∃ t b, (split p e).1 = .lit t b)
  | p, .var k => Or.inl ⟨k, rfl⟩
  | p, .fn j => Or.inr (Or.inl ⟨j, rfl⟩)
  | p, .call j _ _ => Or.inr (Or.inl ⟨j, rfl⟩)
  | p, .nil j => Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
  | p, .lit t b => Or.inr (Or.inr (Or.inr (Or.inr ⟨t, b, rfl⟩)))
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp only [h, ite_true]; exact Or.inr (Or.inr (Or.inl ⟨o, a, b, rfl, h⟩))
    · simp only [h, ite_false]; exact split_prim _ a

/-- With no items, the primary is the expression itself, at the same level. -/
theorem split_items_nil : ∀ (p : Nat) (e : CExpr), (split p e).2.2 = [] →
    (split p e).1 = e ∧ (split p e).2.1 = p
  | p, .var k, _ => ⟨rfl, rfl⟩
  | p, .fn j, _ => ⟨rfl, rfl⟩
  | p, .nil j, _ => ⟨rfl, rfl⟩
  | p, .lit t b, _ => ⟨rfl, rfl⟩
  | p, .call j a as, h => by simp [split] at h
  | p, .bin o a b, h => by
    unfold split at h ⊢
    by_cases hl : binLvl o < p
    · simp [hl]
    · simp only [hl, ite_false] at h; split at h <;> simp at h

theorem rlvl_lit {e : CExpr} (h : 13 < e.rlvl) : ∃ t b, e = .lit t b := by
  cases e <;> simp [CExpr.rlvl] at h ⊢

theorem alvl_ge (o : IntBinOp) (a : CExpr) (h : isRot o = true) : 13 ≤ alvl o a := by
  simp only [alvl, h, ite_true]; cases a <;> simp [CExpr.rlvl]

/-- A literal primary at a level `≤ 13` is followed by an operator, if by any item. -/
theorem split_lit_first : ∀ (p : Nat) (e : CExpr) (t : IntType) (b : BitVec t.width),
    (split p e).1 = .lit t b → (split p e).2.1 ≤ 13 →
    ∀ it ∈ (split p e).2.2.head?, ∃ o c, isRot o = false ∧ it = .binI o c
  | p, .var k, _, _, h, _ => by simp [split] at h
  | p, .fn j, _, _, h, _ => by simp [split] at h
  | p, .nil j, _, _, h, _ => by simp [split] at h
  | p, .lit t' b', _, _, _, _ => by simp [split]
  | p, .call j a as, _, _, h, _ => by simp [split] at h
  | p, .bin o a c, t, b, h, hl => by
    unfold split at h hl ⊢
    by_cases hp : binLvl o < p
    · simp [hp] at h
    · simp only [hp, ite_false] at h hl ⊢
      intro it hit
      cases hI : (split (alvl o a) a).2.2 with
      | cons x xs =>
        rw [hI] at hit
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hit
        subst hit
        exact split_lit_first _ a t b h hl x (by rw [hI]; rfl)
      | nil =>
        obtain ⟨he, hlv⟩ := split_items_nil _ a hI
        rw [hI] at hit
        cases hrot : isRot o
        · simp only [hrot, Bool.false_eq_true, ite_false, List.nil_append, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hit
          exact ⟨o, c, hrot, hit.symm⟩
        · exfalso
          rw [hlv] at hl
          rw [he] at h
          subst h
          simp [alvl, hrot, CExpr.rlvl] at hl

/-! ## Token facts -/

/-- The first token of a printed expression. -/
def HeadE (u : Token) : Prop :=
  u = .lparen ∨ u = .minus ∨ (∃ s, u = .int s) ∨ ∃ x, u = .ident x

theorem headE_ne {u : Token} (h : HeadE u) : u ≠ .rparen ∧ u ≠ .colon := by
  rcases h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem signed_head {w : Nat} (b : BitVec w) (r : List Token) :
    ∃ u r', LexInt.signedKinds b ++ r = u :: r' ∧ HeadE u ∧
      (r'.head? = some .colon → r.head? = some .colon ∧ LexInt.litNeg b = false) := by
  unfold LexInt.signedKinds
  cases LexInt.litNeg b <;> simp [HeadE]

theorem leaf_head (t : IntType) (q : Nat) (b : BitVec t.width) :
    ∃ u r, LexInt.leafKinds t q b = u :: r ∧ HeadE u ∧ r.head? ≠ some .colon := by
  cases t <;> simp only [LexInt.leafKinds]
  · split
    · exact ⟨_, _, rfl, Or.inl rfl, by unfold LexInt.signedKinds; cases LexInt.litNeg b <;> simp⟩
    · unfold LexInt.signedKinds; cases LexInt.litNeg b <;> simp [HeadE]
  · exact ⟨_, _, rfl, Or.inl rfl, by unfold LexInt.signedKinds; cases LexInt.litNeg b <;> simp⟩

theorem recv_head (t : IntType) (b : BitVec t.width) :
    ∃ u r, LexInt.recvKinds t b = u :: r ∧ HeadE u ∧ r.head? ≠ some .colon := by
  cases t
  · exact ⟨_, _, rfl, Or.inl rfl, by unfold LexInt.signedKinds; cases LexInt.litNeg b <;> simp⟩
  · exact leaf_head .i64 Render.pPostfix b

theorem head_app {l r rest : List Token} {u v : Token} (h : l = u :: r)
    (hr : r.head? ≠ some .colon) (hv : v ≠ .colon) :
    l ++ v :: rest = u :: (r ++ v :: rest) ∧ (r ++ v :: rest).head? ≠ some .colon := by
  subst h; cases r <;> simp_all

/-- **The first token**, and no `:` as the second: what `argList` needs to read a plain
argument. -/
theorem kinds_head : ∀ (p : Nat) (b : CExpr), ∃ u r, b.kinds p = u :: r ∧ HeadE u ∧
    r.head? ≠ some .colon
  | _, .var k => ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)), by simp⟩
  | _, .fn j => ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)), by simp⟩
  | _, .call j _ _ => ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)), by simp⟩
  | _, .nil j => ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)), by simp⟩
  | p, .lit t b => by
    simp only [CExpr.kinds]
    split
    · exact recv_head t b
    · exact leaf_head t p b
  | p, .bin o a b => by
    obtain ⟨u, r, h, hu, hr⟩ := kinds_head a.rlvl a
    obtain ⟨u', r', h', hu', hr'⟩ := kinds_head (binLvl o) a
    have hcu := (headE_ne hu).2
    have hcu' := (headE_ne hu').2
    have hc : binTok o ≠ .colon := by
      cases o <;> (try rename_i s; cases s) <;> simp [binTok]
    cases hrot : isRot o <;> by_cases hp : binLvl o < p <;>
      simp only [CExpr.kinds, hrot, hp, ite_true, ite_false, Bool.false_eq_true, h, h',
        List.cons_append, List.append_assoc] <;>
      refine ⟨_, _, rfl, ?_, ?_⟩ <;>
      first
        | exact Or.inl rfl
        | exact hu
        | exact hu'
        | (cases r <;> simp_all <;> done)
        | (cases r' <;> simp_all)

theorem plainHead (c : CExpr) : PlainHeadK (K 0 c) := by
  obtain ⟨u, r, h, hu, hr⟩ := kinds_head 0 c
  exact ⟨u, r, h, (headE_ne hu).1, hr⟩

theorem argList_one {ts : Array LToken} {m i : Nat} {b : CExpr} {rest : List Token}
    {x : Instr Loc} {k : Kind} (hd : (KL ts).drop i = K 0 b ++ .rparen :: rest)
    (he : frun (expr ts m 0 false) i = .ok ((x, k), i + (K 0 b).length)) :
    frun (argList ts (m + 1)) i = .ok ([x], i + (K 0 b).length + 1) := by
  obtain ⟨t0, r0, h0, hh, hr0⟩ := kinds_head 0 b
  obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, r0 ++ .rparen :: rest = t1 :: r1 := by
    cases r0 with
    | nil => exact ⟨_, _, rfl⟩
    | cons y r => exact ⟨_, _, rfl⟩
  have hd1 : (KL ts).drop i = t0 :: t1 :: r1 := by
    rw [hd]; simp only [K]; rw [h0, List.cons_append, h1]
  have ht1 : t1 ≠ .colon := by
    intro hc'
    cases r0 with
    | nil => simp at h1; rw [← h1.1] at hc'; cases hc'
    | cons y r => simp at h1; rw [h1.1, hc'] at hr0; simp at hr0
  refine ArgListParse.argList_seq ⟨⟨t0, t1, r1, hd1, (headE_ne hh).1, ht1⟩,
    by simp only [K]; rw [h0]; simp, ⟨k, he⟩, ⟨rest, fdrop_add hd⟩⟩

theorem identEnd_head (p : Nat) (u : Token) (hu : Stops p u) :
    ∀ items : List (Item CExpr), IdentEnd (headTok K u items)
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

theorem chain_split : ∀ (p : Nat) (e : CExpr) (u : Token), StopsAbove p u →
    ChainOk K p u (split p e).2.2
  | p, .var k, u, _ => trivial
  | p, .fn j, u, _ => trivial
  | p, .nil j, u, _ => trivial
  | p, .lit t b, u, _ => trivial
  | p, .call j a as, u, _ => ⟨fun c _ => plainHead c, trivial⟩
  | p, .bin o a b, u, hu => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, ChainOk]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have ha : alvl o a = binLvl o := by simp [alvl, hr]
        refine chainOk_append K p u _ _ ?_ ?_
        · rw [ha]
          exact chainOk_mono K (by omega) _ _
            (chain_split (binLvl o) a _ (stopsAbove_binTok o hr))
        · exact ⟨by omega, hr, hu (binLvl o) (by omega) (binLvl_le o hr), trivial⟩
      | true =>
        simp only [ite_true]
        refine chainOk_append K p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
        have h13 : binLvl o = 13 := by cases o <;> simp_all [isRot, binLvl]
        have hge := alvl_ge o a hr
        exact chainOk_mono K (by omega) _ _
          (chain_split (alvl o a) a _ (fun l hl hl' => by omega))

/-- A follower of a literal primary at a level `≤ 13`. -/
theorem stops13_of {p : Nat} {u : Token} (hp : p ≤ 13) (h : Stops p u) : Stops 13 u := by
  rcases h with h | ⟨q, b, hq, hlt⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, b, hq, by omega⟩

theorem kinds_paren (o : IntBinOp) (a b : CExpr) (q : Nat) (h : binLvl o < q) :
    (CExpr.bin o a b).kinds q = .lparen :: ((CExpr.bin o a b).kinds 0 ++ [.rparen]) := by
  have h0 : ¬ binLvl o < 0 := by omega
  simp only [CExpr.kinds, h, h0, ite_true, ite_false]

/-! ## The claim, by strong induction on size -/

/-- The expression claim at size bound `m`. -/
def CClaim (ts : Array LToken) (m : Nat) : Prop :=
  ∀ e : CExpr, e.size ≤ m → ∀ (n p : Nat) (u : Token) (r : List Token) (i : Nat),
    (KL ts).drop i = e.kinds p ++ u :: r → Stops p u →
    ∃ x k, frun (expr ts (n + 64 * m) p false) i = .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call)

theorem cclaim_step {ts : Array LToken} (m : Nat) (IA : CClaim ts m) : CClaim ts (m + 1) := by
  intro e hs n p u r i h hu
  -- the unparenthesized case, at any level where `e` needs no parentheses
  have U : ∀ n' p' u' r' i', (KL ts).drop i' = e.kinds p' ++ u' :: r' → Stops p' u' →
      (∀ o a b, e = .bin o a b → ¬ binLvl o < p') →
      ∃ x k, frun (expr ts (n' + 64 * m + 40) p' false) i' =
          .ok ((x, k), i' + (e.kinds p').length) ∧ relocInstr Loc.dummy x = e.wax ∧
          (k = .plain ∨ k = .call) := by
    intro n' p' u' r' i' h' hu' hnp
    have hk := kinds_split p' e
    have hw := wax_split p' e
    have hch := chain_split p' e u' (stopsAbove_of p' u' hu')
    have hG : ∀ it ∈ (split p' e).2.2, ∀ b ∈ it.trees, Right m b := by
      intro it hit b hb
      have := split_items p' e it hit b hb
      show b.size ≤ m
      omega
    have hd : (KL ts).drop i' = (split p' e).1.kinds (split p' e).2.1 ++
        ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r') := by
      rw [h', hk]; simp
    obtain ⟨s0, hs0⟩ := frun_startPos ts i'
    have hIH : ∀ b : CExpr, Right m b → ∀ c p'' v rest j, p'' ≤ 13 →
        (KL ts).drop j = K p'' b ++ v :: rest → Stops p'' v →
        ∃ x k, frun (expr ts (n' + 64 * m + 37 + c) p'' false) j =
          .ok ((x, k), j + (K p'' b).length) ∧ relocInstr Loc.dummy x = b.wax := by
      intro b hb c p'' v rest j _ hj hv
      obtain ⟨x, k, hx, hxw, -⟩ := IA b hb (n' + 37 + c) p'' v rest j hj hv
      refine ⟨x, k, ?_, hxw⟩
      rwa [show n' + 37 + c + 64 * m = n' + 64 * m + 37 + c by omega] at hx
    -- an empty-call primary: the name, then the loop's first step over `( )`
    by_cases hnil : ∃ jj, (split p' e).1 = .nil jj
    · obtain ⟨jj, hpk⟩ := hnil
      rw [hpk] at hd
      have hd3 : (KL ts).drop i' = .ident (Convert.funcName jj) :: .lparen :: .rparen ::
          ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r') := by rw [hd]; rfl
      obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 64 * m + 38) hd3 (by simp [IdentEnd])
      obtain ⟨x, k', hx, hxw, hk'⟩ := ExprTailNil.frun_exprTail_nil_items K CExpr.wax
        kinds_two (fun hd he => argList_one hd he) (Right m) (n' + 64 * m + 37)
        (fun b hb c p'' v rest j hp hj hv => hIH b hb c p'' v rest j hp hj hv)
        p' s0 (mkI (.get ⟨Convert.funcName jj, l⟩) l) .plain (split p' e).2.2 u' r' (i' + 1)
        (fdrop_succ hd3) hch hu' hG
      refine ⟨x, k', ?_, by rw [hxw, hw, hpk]; rfl, hk'⟩
      rw [show n' + 64 * m + 40 = (n' + 64 * m + 39) + 1 by omega, frun_expr_unfold]
      simp only [frun_bind, hs0, hl]
      rw [show n' + 64 * m + 39 = n' + 64 * m + 37 + 1 + 1 by omega, hx, hk, hpk]
      simp [CExpr.kinds]; omega
    -- the primary
    obtain ⟨lhs, hop, hlw⟩ : ∃ lhs, frun (operand ts (n' + 64 * m + 39)) i' =
        .ok ((lhs, .plain), i' + ((split p' e).1.kinds (split p' e).2.1).length) ∧
        relocInstr Loc.dummy lhs = (split p' e).1.wax := by
      rcases split_prim p' e with ⟨kk, hpk⟩ | ⟨jj, hpk⟩ | ⟨o, a, b, hpk, hlt⟩ | ⟨jj, hpk⟩ |
        ⟨tt, bb, hpk⟩
      · rw [hpk] at hd ⊢
        have hd' : (KL ts).drop i' = .ident (Convert.localName kk) ::
            headTok K u' (split p' e).2.2 ::
              ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r').tail := by
          rw [hd]
          cases hit : (split p' e).2.2 with
          | nil => simp [CExpr.kinds, headTok]
          | cons it its =>
            obtain ⟨t', rr, ht⟩ := item_kinds_cons K it
            simp [CExpr.kinds, headTok, ht]
        obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 64 * m + 38) hd'
          (identEnd_head p' u' hu' _)
        exact ⟨_, hl, rfl⟩
      · rw [hpk] at hd ⊢
        have hd' : (KL ts).drop i' = .ident (Convert.funcName jj) ::
            headTok K u' (split p' e).2.2 ::
              ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r').tail := by
          rw [hd]
          cases hit : (split p' e).2.2 with
          | nil => simp [CExpr.kinds, headTok]
          | cons it its =>
            obtain ⟨t', rr, ht⟩ := item_kinds_cons K it
            simp [CExpr.kinds, headTok, ht]
        obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 64 * m + 38) hd'
          (identEnd_head p' u' hu' _)
        exact ⟨_, hl, rfl⟩
      · rw [hpk] at hd ⊢
        rw [kinds_paren o a b _ hlt] at hd ⊢
        have hsz : (CExpr.bin o a b).size ≤ m := by
          have hlt' : (split p' e).1.size < e.size := by
            cases e with
            | bin o' a' b' => exact split_size_lt p' o' a' b' (hnp o' a' b' rfl)
            | _ => simp [split] at hpk
          rw [hpk] at hlt'; omega
        have hin : (KL ts).drop (i' + 1) = (CExpr.bin o a b).kinds 0 ++ .rparen ::
            ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r') := by
          rw [fdrop_succ hd]; simp
        obtain ⟨x, kx, hx, hxw, _⟩ := IA _ hsz (n' + 38) 0 .rparen _ (i' + 1) hin
          (Or.inl (by simp))
        rw [show n' + 38 + 64 * m = n' + 64 * m + 38 by omega] at hx
        refine ⟨x, ?_, hxw⟩
        have hj := fdrop_add hin
        have hd' : (KL ts).drop i' = .lparen :: ((CExpr.bin o a b).kinds 0 ++ .rparen ::
            ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r')) := by
          rw [hd]; simp
        rw [CTreeLeafParse.operand_paren_any hd' hx hj]
        simp; omega
      · exact absurd ⟨jj, hpk⟩ hnil
      · -- a literal primary: a `.method` receiver above level `13`, else a leaf
        have hd' : (KL ts).drop i' = (CExpr.lit tt bb).kinds (split p' e).2.1 ++
            headTok K u' (split p' e).2.2 ::
              ((split p' e).2.2.flatMap (Item.kinds K) ++ u' :: r').tail := by
          rw [hd, hpk]
          cases hit : (split p' e).2.2 with
          | nil => simp [headTok]
          | cons it its =>
            obtain ⟨t', rr, ht⟩ := item_kinds_cons K it
            simp [headTok, ht]
        rw [hpk]
        by_cases hq : 13 < (split p' e).2.1
        · simp only [CExpr.kinds, hq, ite_true] at hd' ⊢
          obtain ⟨x, hx, hw⟩ := CTreeRecvParse.operand_recvKinds (n := n' + 64 * m + 33) hd'
          exact ⟨x, hx, hw⟩
        · simp only [CExpr.kinds, hq, ite_false] at hd' ⊢
          have hst : Stops 13 (headTok K u' (split p' e).2.2) := by
            cases hit : (split p' e).2.2 with
            | nil =>
              obtain ⟨-, hlv⟩ := split_items_nil p' e hit
              exact stops13_of (by omega) hu'
            | cons it its =>
              obtain ⟨o, c, hr, rfl⟩ := split_lit_first p' e tt bb hpk (by omega) it
                (by rw [hit]; rfl)
              simp only [headTok, Item.kinds, List.headD_cons]
              exact Or.inr ⟨_, _, binOpOf_binTok o hr, by have := binLvl_le o hr; omega⟩
          obtain ⟨x, hx, hw⟩ := CTreeLeafParse.operand_leafKinds tt _ bb
            (n := n' + 64 * m + 33) hd' (fun _ => hst)
          exact ⟨x, hx, hw⟩
    -- the operator loop
    obtain ⟨x, k', hx, hxw, hk'⟩ := ExprTailKind.frun_exprTail_items_any K CExpr.wax
      kinds_two (fun hd he => argList_one hd he) (Right m) (n' + 64 * m + 37)
      (fun b hb c p'' v rest j hp hj hv => hIH b hb c p'' v rest j hp hj hv)
      p' s0 lhs .plain (split p' e).2.2 u' r' _ (fdrop_add hd) hch hu' hG (Or.inl rfl)
    refine ⟨x, k', ?_, by rw [hxw, hlw, hw], hk'⟩
    rw [show n' + 64 * m + 40 = (n' + 64 * m + 39) + 1 by omega, frun_expr_unfold]
    simp only [frun_bind, hs0, hop]
    rw [show n' + 64 * m + 39 = n' + 64 * m + 37 + 1 + 1 by omega, hx, hk]
    simp [Nat.add_assoc]
  -- the general case
  by_cases hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p
  · obtain ⟨o, a, b, rfl, hlt⟩ := hp
    rw [kinds_paren o a b p hlt] at h ⊢
    have h' : (KL ts).drop i = .lparen :: ((CExpr.bin o a b).kinds 0 ++ .rparen :: u :: r) := by
      rw [h]; simp
    have hin : (KL ts).drop (i + 1) = (CExpr.bin o a b).kinds 0 ++ .rparen :: u :: r :=
      fdrop_succ h'
    obtain ⟨x, kx, hx, hxw, _⟩ := U (n + 22) 0 .rparen (u :: r) (i + 1) hin (Or.inl (by simp))
      (fun o' a' b' _ hl => by omega)
    have hop := CTreeLeafParse.operand_paren_any (n := n + 22 + 64 * m + 40) h' hx (fdrop_add hin)
    obtain ⟨s0, hs0⟩ := frun_startPos ts i
    have hend : (KL ts).drop (i + 1 + ((CExpr.bin o a b).kinds 0).length + 1) = u :: r :=
      fdrop_succ (fdrop_add hin)
    refine ⟨x, .plain, ?_, hxw, Or.inl rfl⟩
    rw [show n + 64 * (m + 1) = (n + 22 + 64 * m + 40 + 1) + 1 by omega, frun_expr_unfold]
    simp only [frun_bind, hs0, hop]
    rw [CTreeLeafParse.exprTail_stops_at hend hu]
    simp; omega
  · have hnp : ∀ o a b, e = .bin o a b → ¬ binLvl o < p :=
      fun o a b he hl => hp ⟨o, a, b, he, hl⟩
    obtain ⟨x, k, hx, hxw, hk⟩ := U (n + 24) p u r i h hu hnp
    exact ⟨x, k, by rwa [show n + 24 + 64 * m + 40 = n + 64 * (m + 1) by omega] at hx, hxw, hk⟩

/-- **The claim at every size.** -/
theorem frun_c {ts : Array LToken} : ∀ m, CClaim ts m
  | 0 => fun e hs => absurd hs (by have := size_pos e; omega)
  | m + 1 => cclaim_step m (frun_c m)

/-- **An expression composing operators and calls**, read up to any `Stops p` follower, at fuel
`n + 64 * e.size`. -/
theorem frun_expr_c {ts : Array LToken} (e : CExpr) (n p : Nat) (u : Token) (r : List Token)
    (i : Nat) (h : (KL ts).drop i = e.kinds p ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (n + 64 * e.size) p false) i = .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call) :=
  frun_c e.size e (le_refl _) n p u r i h hu

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse
