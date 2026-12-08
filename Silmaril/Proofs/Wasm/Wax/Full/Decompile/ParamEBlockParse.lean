module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoop
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeModuleParse
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: production parse of the block subprofile's tokens

A tree printed at level `p` splits into a primary and operator items (`split`), as in
`LTreeParse`. The primary is a parameter, a parenthesized subtree, or a block `do T { b; }`.

* A block primary is read by `BlockOperandParse.operand_block` from a production `blockInstr`
  result, tagged `.block`. The operator items after it are read from a `.plain` left operand by
  `ExprTailKind.frun_exprTail_items_any`, the operator loop whose operands may report any kind,
  so a right operand may itself be led by a block. `BlockOperandParse.exprTail_kind` then moves
  the result to the `.block` left operand.
* A block's `blockInstr` result comes from `BlockParse.blockInstr_do_typed` over production
  `stmtList`. `StmtBlockParse.stmtList_blk` reads its one item: a statement (`BlkSeq.stmt`), or
  a nested bare block followed by `;` (`BlkSeq.blockSemi`).

`frun_b` proves both claims by strong induction on size, with explicit fuel.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse (StmtSeq)

variable (t : IntType)

/-! ## Splitting a tree into a primary and operator items -/

/-- Split a tree printed at `p` into a primary (printed at the returned level) and items. -/
def split : Nat → BTree → BTree × Nat × List (Item BTree)
  | p, .local k => (.local k, p, [])
  | p, .blk e => (.blk e, p, [])
  | p, .bin o a b =>
    if binLvl o < p then (.bin o a b, p, []) else
    let r := split (binLvl o) a
    (r.1, r.2.1, r.2.2 ++ (if isRot o then [.getI (rotName o), .callI b] else [.binI o b]))

theorem kinds_split : ∀ (p : Nat) (e : BTree),
    e.kinds t p = (split p e).1.kinds t (split p e).2.1 ++
      (split p e).2.2.flatMap (Item.kinds (BTree.kinds t))
  | p, .local k => by simp [split]
  | p, .blk e => by simp [split]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      rw [BTree.kinds]
      have ih := kinds_split (binLvl o) a
      cases o <;> simp_all [isRot, binLvl, Item.kinds]

theorem wax_split : ∀ (p : Nat) (e : BTree),
    e.wax t = (split p e).2.2.foldl (Item.apply (BTree.wax t)) ((split p e).1.wax t)
  | p, .local k => rfl
  | p, .blk e => rfl
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false, List.foldl_append]
      rw [← wax_split (binLvl o) a]
      cases o <;> rfl

def StopsAbove (p : Nat) (u : Token) : Prop := ∀ l, p ≤ l → l ≤ 10 → Stops (l + 1) u

theorem stopsAbove_binTok (o : IntBinOp) (h : isRot o = false) :
    StopsAbove (binLvl o) (binTok o) := by
  intro l hl _
  refine Or.inr ?_
  cases o <;> (rename_i s; cases s) <;> simp_all [isRot, binTok, binLvl, binOpOf?] <;> omega

theorem stopsAbove_of (p : Nat) (u : Token) (h : Stops p u) : StopsAbove p u := by
  intro l hl _
  rcases h with h | ⟨q, b, hq, hlt⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, b, hq, by omega⟩

theorem chain_split : ∀ (p : Nat) (e : BTree) (u : Token), StopsAbove p u →
    ChainOk (BTree.kinds t) p u (split p e).2.2
  | p, .local k, u, _ => trivial
  | p, .blk _, u, _ => trivial
  | p, .bin o a b, u, hu => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, ChainOk]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine chainOk_append (BTree.kinds t) p u _ _ ?_ ?_
        · exact chainOk_mono (BTree.kinds t) (by omega) _ _
            (chain_split (binLvl o) a _ (stopsAbove_binTok o hr))
        · exact ⟨by omega, hr, hu (binLvl o) (by omega) (binLvl_le o hr), trivial⟩
      | true =>
        simp only [ite_true]
        refine chainOk_append (BTree.kinds t) p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
        have h13 : binLvl o = 13 := by cases o <;> simp_all [isRot, binLvl]
        rw [h13]
        exact chainOk_mono (BTree.kinds t) (by omega) _ _
          (chain_split 13 a _ (fun l hl hl' => by omega))

theorem split_size : ∀ (p : Nat) (e : BTree), (split p e).1.size ≤ e.size
  | p, .local k => le_refl _
  | p, .blk e => le_refl _
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      have := split_size (binLvl o) a
      simp [BTree.size]; omega

theorem split_size_lt (p : Nat) (o : IntBinOp) (a b : BTree) (h : ¬ binLvl o < p) :
    (split p (.bin o a b)).1.size < (BTree.bin o a b).size := by
  unfold split
  simp only [h, ite_false]
  have := split_size (binLvl o) a
  simp [BTree.size]; omega

/-- What the operator loop needs of each right operand. -/
def Right (m : Nat) (b : BTree) : Prop := b.size ≤ m

theorem split_items : ∀ (p : Nat) (e : BTree), ∀ it ∈ (split p e).2.2,
    ∀ b ∈ it.trees, b.size < e.size
  | p, .local k => by simp [split]
  | p, .blk _ => by simp [split]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      intro it hit c hc
      rw [List.mem_append] at hit
      rcases hit with hit | hit
      · have := split_items _ a it hit c hc
        simp [BTree.size]; omega
      · split at hit <;> simp at hit <;> rcases hit with rfl | rfl <;>
          simp_all [Item.trees, BTree.size] <;> omega

theorem split_prim : ∀ (p : Nat) (e : BTree),
    (∃ k, (split p e).1 = .local k) ∨ (∃ c, (split p e).1 = .blk c) ∨
      (∃ o a b, (split p e).1 = .bin o a b ∧ binLvl o < (split p e).2.1)
  | p, .local k => Or.inl ⟨k, rfl⟩
  | p, .blk c => Or.inr (Or.inl ⟨c, rfl⟩)
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp only [h, ite_true]; exact Or.inr (Or.inr ⟨o, a, b, rfl, h⟩)
    · simp only [h, ite_false]; exact split_prim _ a

/-- A block primary means the leftmost atom is a block. -/
theorem split_blk_lead : ∀ (p : Nat) (e : BTree) (c : BTree), (split p e).1 = .blk c →
    e.lead = true
  | p, .local k, c, h => by simp [split] at h
  | p, .blk _, c, _ => rfl
  | p, .bin o a b, c, h => by
    unfold split at h
    by_cases hp : binLvl o < p
    · simp [hp] at h
    · simp only [hp, ite_false] at h
      exact split_blk_lead _ a c h

/-! ## Token facts -/

theorem colon_not_mem : ∀ (p : Nat) (b : BTree), Token.colon ∉ b.kinds t p
  | _, .local _ => by simp [BTree.kinds]
  | _, .blk e => by
    have := colon_not_mem 0 e
    simp only [BTree.kinds]
    split <;> simp_all
  | p, .bin o a b => by
    have ha := colon_not_mem 13 a
    have ha' := colon_not_mem (binLvl o) a
    have hb := colon_not_mem 2 b
    have hb' := colon_not_mem (binLvl o + 1) b
    have ht : Token.colon ≠ binTok o := by cases o <;> (try rename_i s; cases s) <;> simp [binTok]
    simp only [BTree.kinds]
    split <;> split <;> simp_all

theorem kinds_head : ∀ (p : Nat) (b : BTree), ∃ u r, b.kinds t p = u :: r ∧
    (u = .lparen ∨ u = .do_ ∨ ∃ k, u = .ident (Convert.localName k))
  | _, .local k => ⟨_, _, rfl, Or.inr (Or.inr ⟨k.val, rfl⟩)⟩
  | _, .blk _ => ⟨_, _, rfl, Or.inr (Or.inl rfl)⟩
  | p, .bin o a b => by
    simp only [BTree.kinds]
    split
    · exact ⟨_, _, rfl, Or.inl rfl⟩
    · split
      · obtain ⟨u, r, h, hu⟩ := kinds_head 13 a
        exact ⟨u, _, by rw [h]; rfl, hu⟩
      · obtain ⟨u, r, h, hu⟩ := kinds_head (binLvl o) a
        exact ⟨u, _, by rw [h]; rfl, hu⟩

/-- A tree whose leftmost atom is not a block starts with `(` or an identifier. -/
theorem kinds_head_plain : ∀ (p : Nat) (b : BTree), b.lead = false → ∃ u r, b.kinds t p = u :: r ∧
    (u = .lparen ∨ ∃ k, u = .ident (Convert.localName k))
  | _, .local k, _ => ⟨_, _, rfl, Or.inr ⟨k.val, rfl⟩⟩
  | _, .blk _, h => by simp [BTree.lead] at h
  | p, .bin o a b, h => by
    simp only [BTree.kinds]
    split
    · exact ⟨_, _, rfl, Or.inl rfl⟩
    · split
      · obtain ⟨u, r, hk, hu⟩ := kinds_head_plain 13 a h
        exact ⟨u, _, by rw [hk]; rfl, hu⟩
      · obtain ⟨u, r, hk, hu⟩ := kinds_head_plain (binLvl o) a h
        exact ⟨u, _, by rw [hk]; rfl, hu⟩

theorem kinds_two (b : BTree) : b.kinds t 2 = b.kinds t 0 :=
  Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex.kinds_low t b 2 (by omega)

theorem argList_one {ts : Array LToken} {m i : Nat} {b : BTree} {rest : List Token}
    {x : Instr Loc} {k : Kind} (hd : (KL ts).drop i = b.kinds t 0 ++ .rparen :: rest)
    (he : frun (expr ts m 0 false) i = .ok ((x, k), i + (b.kinds t 0).length)) :
    frun (argList ts (m + 1)) i = .ok ([x], i + (b.kinds t 0).length + 1) := by
  obtain ⟨t0, r0, h0, hh⟩ := kinds_head t 0 b
  obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, r0 ++ .rparen :: rest = t1 :: r1 := by
    cases r0 with
    | nil => exact ⟨_, _, rfl⟩
    | cons y r => exact ⟨_, _, rfl⟩
  have hd1 : (KL ts).drop i = t0 :: t1 :: r1 := by rw [hd, h0, List.cons_append, h1]
  have ht1 : t1 ≠ .colon := by
    intro hc'
    cases r0 with
    | nil => simp at h1; rw [← h1.1] at hc'; cases hc'
    | cons y r =>
      simp at h1
      have hcm : Token.colon ∈ b.kinds t 0 := by rw [h0]; simp [h1.1, hc']
      exact colon_not_mem t 0 b hcm
  have hne : t0 ≠ .rparen := by
    rcases hh with rfl | rfl | ⟨_, rfl⟩ <;> simp
  refine ArgListParse.argList_seq ⟨⟨t0, t1, r1, hd1, hne, ht1⟩, by rw [h0]; simp, ⟨k, he⟩,
    ⟨rest, fdrop_add hd⟩⟩

theorem lead_eq : ∀ e : BTree, e.lead = (e.isBlk || e.swb)
  | .local _ => rfl
  | .blk _ => rfl
  | .bin _ a _ => by
    simp only [BTree.lead, BTree.isBlk, BTree.swb, Bool.false_or]
    exact lead_eq a

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse (stmtSafe sty sty_full sty_name)

theorem kinds_safe : ∀ (p : Nat) (b : BTree), (b.kinds t p).all stmtSafe = true
  | _, .local _ => rfl
  | _, .blk e => by
    have := kinds_safe 0 e
    simp only [BTree.kinds]
    split <;> simp_all [List.all_append] <;> (cases t <;> decide)
  | p, .bin o a b => by
    have ha := kinds_safe 13 a
    have ha' := kinds_safe (binLvl o) a
    have hb := kinds_safe 2 b
    have hb' := kinds_safe (binLvl o + 1) b
    have ht : stmtSafe (binTok o) = true := by
      cases o <;> (try rename_i s; cases s) <;> rfl
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    simp only [BTree.kinds]
    split <;> split <;> simp [List.all_append, ha, ha', hb, hb', ht, hid] <;> decide

theorem identEnd_head (p : Nat) (u : Token) (hu : Stops p u) :
    ∀ items : List (Item BTree), IdentEnd (headTok (BTree.kinds t) u items)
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

theorem size_pos : ∀ e : BTree, 1 ≤ e.size
  | .local _ => le_refl _
  | .bin _ a b => by simp [BTree.size]
  | .blk _ => by simp [BTree.size]

theorem kinds_paren (o : IntBinOp) (a b : BTree) (q : Nat) (h : binLvl o < q) :
    (BTree.bin o a b).kinds t q = .lparen :: ((BTree.bin o a b).kinds t 0 ++ [.rparen]) := by
  have h0 : ¬ binLvl o < 0 := by omega
  simp only [BTree.kinds, h, h0, ite_true, ite_false]

theorem frun_expr_unfold {ts : Array LToken} (N p i : Nat) :
    frun (expr ts (N + 1) p false) i = frun (do
      let s ← startPos ts
      let (lhs, k) ← operand ts N
      exprTail ts N p false s lhs k) i := rfl

theorem reloc_block (y : Instr Loc) (lb l : Loc) (W : Instr Loc)
    (hy : relocInstr Loc.dummy y = W) :
    relocInstr Loc.dummy (mkI (.block none { params := [], results := [(sty t).full] } ⟨[y], lb⟩) l) =
      Convert.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ (Convert.L [W])) := by
  rw [sty_full]
  cases t <;>
  simp [mkI, relocInstr, relocDesc, Convert.mk, Convert.L, Instr.noLoc, Instr.ofDesc, Located.noLoc,
    relocFuncType, relocBlock, relocInstrs, relocHints, hy, Convert.numType, relocValType]

/-! ## A tree as a statement -/

/-- **A statement** that is not a bare block, from an expression parse of its tree. -/
theorem stmt_seq {ts : Array LToken} {N i : Nat} {e : BTree} {r : List Token}
    (hnb : e.isBlk = false) (h : (KL ts).drop i = e.stmtKinds t ++ .semi :: r)
    (hE : ∀ (c : Nat) (u : Token) (r' : List Token) (j : Nat),
      (KL ts).drop j = e.kinds t 0 ++ u :: r' → Stops 0 u →
      ∃ x k, frun (expr ts (N + c) 0 false) j = .ok ((x, k), j + (e.kinds t 0).length) ∧
        relocInstr Loc.dummy x = e.wax t ∧ (e.lead = false → k = .plain ∨ k = .call)) :
    ∃ x, StmtSeq ts (N + 4) i [x] (i + (e.stmtKinds t).length + 1) ∧
      relocInstr Loc.dummy x = e.wax t := by
  unfold BTree.stmtKinds at h ⊢
  by_cases hs : e.swb = true
  · simp only [hs, ite_true] at h ⊢
    have h' : (KL ts).drop i = .lparen :: (e.kinds t 0 ++ .rparen :: .semi :: r) := by
      rw [h]; simp
    obtain ⟨x, k, hx, hw, -⟩ := hE 0 .rparen (.semi :: r) (i + 1) (fdrop_succ h')
      (Or.inl (by simp))
    have hj : (KL ts).drop (i + 1 + (e.kinds t 0).length) = .rparen :: .semi :: r :=
      fdrop_add (fdrop_succ h')
    have hop := CTreeLeafParse.operand_paren_any (n := N) h' (by simpa using hx) hj
    have hq : (KL ts).drop (i + 1 + (e.kinds t 0).length + 1) = .semi :: r := fdrop_succ hj
    obtain ⟨s0, hs0⟩ := frun_startPos ts i
    have he : frun (expr ts (N + 2) 0 false) i =
        .ok ((x, .plain), i + 1 + (e.kinds t 0).length + 1) := by
      rw [frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      exact CTreeLeafParse.exprTail_stops_at hq (Or.inl (by simp))
    have hst := StmtListParse.stmtSeq_cons_lit (n := N + 2) (es := []) (j := i + 1 +
      (e.kinds t 0).length + 1 + 1) h' (Or.inr (Or.inl rfl)) he (Or.inl rfl) (by omega) hq rfl
    refine ⟨x, ?_, hw⟩
    have : i + (Token.lparen :: (e.kinds t 0 ++ [Token.rparen])).length + 1 =
        i + 1 + (e.kinds t 0).length + 1 + 1 := by simp; omega
    rw [this]; exact hst
  · simp only [hs, Bool.false_eq_true, ite_false] at h ⊢
    have hl : e.lead = false := by rw [lead_eq, hnb]; simpa using hs
    obtain ⟨x, k, hx, hw, hk⟩ := hE 2 .semi r i h (Or.inl (by simp))
    have hq : (KL ts).drop (i + (e.kinds t 0).length) = .semi :: r := fdrop_add h
    obtain ⟨u0, r0, h0, hu0⟩ := kinds_head_plain t 0 e hl
    have hpos : 0 < (e.kinds t 0).length := by rw [h0]; simp
    refine ⟨x, ?_, hw⟩
    rcases hu0 with rfl | ⟨kk, rfl⟩
    · have hd : (KL ts).drop i = .lparen :: (r0 ++ .semi :: r) := by rw [h, h0]; rfl
      exact StmtListParse.stmtSeq_cons_lit (n := N + 2) (es := []) hd (Or.inr (Or.inl rfl)) hx
        (hk hl) (by omega) hq rfl
    · obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, r0 ++ .semi :: r = t1 :: r1 := by
        cases r0 with
        | nil => exact ⟨_, _, rfl⟩
        | cons y r => exact ⟨_, _, rfl⟩
      have hd : (KL ts).drop i = .ident (Convert.localName kk) :: t1 :: r1 := by
        rw [h, h0, List.cons_append, h1]
      have hsafe : stmtSafe t1 = true := by
        cases r0 with
        | nil => simp at h1; rw [← h1.1]; rfl
        | cons y rr =>
          simp at h1
          have := kinds_safe t 0 e
          rw [h0, List.all_cons, Bool.and_eq_true, List.all_eq_true] at this
          exact this.2 t1 (by simp [h1.1])
      simp only [stmtSafe, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hsafe
      exact StmtListParse.stmtSeq_cons_ident (n := N + 2) (es := []) hd hsafe.1 hsafe.2 hx
        (hk hl) (by omega) hq rfl

/-! ## The induction -/

/-- The expression claim at size bound `m`. -/
def ExprClaim (ts : Array LToken) (m : Nat) : Prop :=
  ∀ e : BTree, e.size ≤ m → ∀ (n p : Nat) (u : Token) (r : List Token) (i : Nat),
    (KL ts).drop i = e.kinds t p ++ u :: r → Stops p u →
    ∃ x k, frun (expr ts (n + 64 * m) p false) i = .ok ((x, k), i + (e.kinds t p).length) ∧
      relocInstr Loc.dummy x = e.wax t ∧ (e.lead = false → k = .plain ∨ k = .call)

/-- The block claim for bodies of size at most `m`. -/
def BlockClaim (ts : Array LToken) (m : Nat) : Prop :=
  ∀ b : BTree, b.size ≤ m → ∀ (n i : Nat) (r : List Token),
    (KL ts).drop i = (BTree.blk b).kinds t 0 ++ r →
    ∃ x, frun (blockInstr ts (n + 64 * m + 16)) i =
        .ok (x, i + ((BTree.blk b).kinds t 0).length) ∧
      relocInstr Loc.dummy x = (BTree.blk b).wax t

theorem exprClaim_step {ts : Array LToken} (m : Nat) (IA : ExprClaim t ts m)
    (IB : BlockClaim t ts m) : ExprClaim t ts (m + 1) := by
  intro e hs n p u r i h hu
  -- the unparenthesized case, at any level where `e` needs no parentheses
  have U : ∀ n' p' u' r' i', (KL ts).drop i' = e.kinds t p' ++ u' :: r' → Stops p' u' →
      (∀ o a b, e = .bin o a b → ¬ binLvl o < p') →
      ∃ x k, frun (expr ts (n' + 64 * m + 40) p' false) i' =
          .ok ((x, k), i' + (e.kinds t p').length) ∧ relocInstr Loc.dummy x = e.wax t ∧
          (e.lead = false → k = .plain ∨ k = .call) := by
    intro n' p' u' r' i' h' hu' hnp
    have hk := kinds_split t p' e
    have hw := wax_split t p' e
    have hch := chain_split t p' e u' (stopsAbove_of p' u' hu')
    have hG : ∀ it ∈ (split p' e).2.2, ∀ b ∈ it.trees, Right m b := by
      intro it hit b hb
      have := split_items p' e it hit b hb
      show b.size ≤ m
      omega
    have hd : (KL ts).drop i' = (split p' e).1.kinds t (split p' e).2.1 ++
        ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r') := by
      rw [h', hk]; simp
    obtain ⟨s0, hs0⟩ := frun_startPos ts i'
    have hIH : ∀ b : BTree, Right m b → ∀ c p'' v rest j, p'' ≤ 13 →
        (KL ts).drop j = b.kinds t p'' ++ v :: rest → Stops p'' v →
        ∃ x k, frun (expr ts (n' + 64 * m + 37 + c) p'' false) j =
          .ok ((x, k), j + (b.kinds t p'').length) ∧ relocInstr Loc.dummy x = b.wax t := by
      intro b hb c p'' v rest j _ hj hv
      obtain ⟨x, k, hx, hxw, -⟩ := IA b hb (n' + 37 + c) p'' v rest j hj hv
      refine ⟨x, k, ?_, hxw⟩
      rwa [show n' + 37 + c + 64 * m = n' + 64 * m + 37 + c by omega] at hx
    -- the primary
    obtain ⟨lhs, kl, hop, hlw, hkl⟩ : ∃ lhs kl, frun (operand ts (n' + 64 * m + 39)) i' =
        .ok ((lhs, kl), i' + ((split p' e).1.kinds t (split p' e).2.1).length) ∧
        relocInstr Loc.dummy lhs = (split p' e).1.wax t ∧
        (kl = .plain ∨ (kl = .block ∧ e.lead = true)) := by
      rcases split_prim p' e with ⟨kk, hpk⟩ | ⟨c, hpk⟩ | ⟨o, a, b, hpk, hlt⟩
      · rw [hpk] at hd ⊢
        have hd' : (KL ts).drop i' = .ident (Convert.localName kk.val) ::
            headTok (BTree.kinds t) u' (split p' e).2.2 ::
              ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r').tail := by
          rw [hd]
          cases hit : (split p' e).2.2 with
          | nil => simp [BTree.kinds, headTok]
          | cons it its =>
            obtain ⟨t', rr, ht⟩ := item_kinds_cons (BTree.kinds t) it
            simp [BTree.kinds, headTok, ht]
        obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 64 * m + 38) hd'
          (identEnd_head t p' u' hu' _)
        exact ⟨_, _, hl, rfl, Or.inl rfl⟩
      · rw [hpk] at hd ⊢
        have hcs : c.size ≤ m := by
          have := split_size p' e; rw [hpk] at this; simp [BTree.size] at this; omega
        obtain ⟨x, hx, hxw⟩ := IB c hcs (n' + 22) i'
          ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r') (by rw [hd]; rfl)
        have hdo : (KL ts).drop i' = .do_ :: (([Token.ident (tyName t), .lbrace] ++
            c.stmtKinds t ++ [.semi, .rbrace]) ++
            ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r')) := by
          rw [hd]; simp [BTree.kinds, BTree.stmtKinds]
        have hob := BlockOperandParse.operand_block hdo rfl
          (by rwa [show n' + 22 + 64 * m + 16 = n' + 64 * m + 38 by omega] at hx)
        exact ⟨x, .block, hob, hxw, Or.inr ⟨rfl, split_blk_lead p' e c hpk⟩⟩
      · rw [hpk] at hd ⊢
        rw [kinds_paren t o a b _ hlt] at hd ⊢
        have hsz : (BTree.bin o a b).size ≤ m := by
          have hlt' : (split p' e).1.size < e.size := by
            cases e with
            | «local» kk => simp [split] at hpk
            | blk _ => simp [split] at hpk
            | bin o' a' b' => exact split_size_lt p' o' a' b' (hnp o' a' b' rfl)
          rw [hpk] at hlt'; omega
        have hin : (KL ts).drop (i' + 1) = (BTree.bin o a b).kinds t 0 ++ .rparen ::
            ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r') := by
          rw [fdrop_succ hd]; simp
        obtain ⟨x, kx, hx, hxw, _⟩ := IA _ hsz (n' + 38) 0 .rparen _ (i' + 1) hin
          (Or.inl (by simp))
        rw [show n' + 38 + 64 * m = n' + 64 * m + 38 by omega] at hx
        refine ⟨x, .plain, ?_, hxw, Or.inl rfl⟩
        have hj := fdrop_add hin
        have hd' : (KL ts).drop i' = .lparen :: ((BTree.bin o a b).kinds t 0 ++ .rparen ::
            ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r')) := by
          rw [hd]; simp
        rw [CTreeLeafParse.operand_paren_any hd' hx hj]
        simp; omega
    -- the operator loop
    obtain ⟨x, k', hx, hxw, hk'⟩ := ExprTailKind.frun_exprTail_items_any (BTree.kinds t)
      (BTree.wax t)
      (kinds_two t) (fun hd he => argList_one t hd he) (Right m) (n' + 64 * m + 37)
      (fun b hb c p'' v rest j hp hj hv => hIH b hb c p'' v rest j hp hj hv)
      p' s0 lhs .plain (split p' e).2.2 u' r' _ (fdrop_add hd) hch hu' hG (Or.inl rfl)
    have hfuel : n' + 64 * m + 40 = (n' + 64 * m + 39) + 1 := by omega
    rcases hkl with rfl | ⟨rfl, hlead⟩
    · refine ⟨x, k', ?_, by rw [hxw, hlw, hw], fun _ => hk'⟩
      rw [hfuel, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n' + 64 * m + 39 = n' + 64 * m + 37 + 1 + 1 by omega, hx, hk]
      simp [Nat.add_assoc]
    · obtain ⟨k'', hx''⟩ := BlockOperandParse.exprTail_kind hx .block
      refine ⟨x, k'', ?_, by rw [hxw, hlw, hw], fun hl => by rw [hlead] at hl; cases hl⟩
      rw [hfuel, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n' + 64 * m + 39 = n' + 64 * m + 37 + 1 + 1 by omega, hx'', hk]
      simp [Nat.add_assoc]
  -- the general case
  by_cases hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p
  · obtain ⟨o, a, b, rfl, hlt⟩ := hp
    rw [kinds_paren t o a b p hlt] at h ⊢
    have h' : (KL ts).drop i = .lparen :: ((BTree.bin o a b).kinds t 0 ++ .rparen :: u :: r) := by
      rw [h]; simp
    have hin : (KL ts).drop (i + 1) = (BTree.bin o a b).kinds t 0 ++ .rparen :: u :: r :=
      fdrop_succ h'
    obtain ⟨x, kx, hx, hxw, _⟩ := U (n + 22) 0 .rparen (u :: r) (i + 1) hin (Or.inl (by simp))
      (fun o' a' b' _ hl => by omega)
    have hop := CTreeLeafParse.operand_paren_any (n := n + 22 + 64 * m + 40) h' hx (fdrop_add hin)
    obtain ⟨s0, hs0⟩ := frun_startPos ts i
    have hend : (KL ts).drop (i + 1 + ((BTree.bin o a b).kinds t 0).length + 1) = u :: r :=
      fdrop_succ (fdrop_add hin)
    refine ⟨x, .plain, ?_, hxw, fun _ => Or.inl rfl⟩
    rw [show n + 64 * (m + 1) = (n + 22 + 64 * m + 40 + 1) + 1 by omega, frun_expr_unfold]
    simp only [frun_bind, hs0, hop]
    rw [CTreeLeafParse.exprTail_stops_at hend hu]
    simp; omega
  · have hnp : ∀ o a b, e = .bin o a b → ¬ binLvl o < p :=
      fun o a b he hl => hp ⟨o, a, b, he, hl⟩
    obtain ⟨x, k, hx, hxw, hk⟩ := U (n + 24) p u r i h hu hnp
    exact ⟨x, k, by rwa [show n + 24 + 64 * m + 40 = n + 64 * (m + 1) by omega] at hx, hxw, hk⟩

theorem blockClaim_step {ts : Array LToken} (m : Nat) (IA : ExprClaim t ts (m + 1))
    (IB : BlockClaim t ts m) : BlockClaim t ts (m + 1) := by
  intro b hs n i r h
  have hk : (BTree.blk b).kinds t 0 =
      [.do_, .ident (sty t).name, .lbrace] ++ b.stmtKinds t ++ [.semi, .rbrace] := by
    rw [sty_name]; rfl
  rw [hk] at h ⊢
  have h' : (KL ts).drop i = .do_ :: .ident (sty t).name :: .lbrace ::
      (b.stmtKinds t ++ .semi :: .rbrace :: r) := by rw [h]; simp
  have h3 : (KL ts).drop (i + 3) = b.stmtKinds t ++ .semi :: .rbrace :: r :=
    fdrop_succ (fdrop_succ (fdrop_succ h'))
  -- the body, as one `stmtList` item
  obtain ⟨y, bs, hseq, hyw⟩ : ∃ y bs, StmtBlockParse.BlkSeq ts (n + 64 * m + 77) (i + 3) [y] bs
      (i + 3 + (b.stmtKinds t).length + 1) ∧ relocInstr Loc.dummy y = b.wax t := by
    by_cases hb : b.isBlk = true
    · obtain ⟨c, rfl⟩ : ∃ c, b = .blk c := by
        cases b with
        | blk c => exact ⟨c, rfl⟩
        | _ => simp [BTree.isBlk] at hb
      have hcs : c.size ≤ m := by simp [BTree.size] at hs; omega
      have hsk : (BTree.blk c).stmtKinds t = (BTree.blk c).kinds t 0 := rfl
      rw [hsk] at h3 ⊢
      obtain ⟨x, hx, hxw⟩ := IB c hcs (n + 61) (i + 3) _ h3
      have hdo : (KL ts).drop (i + 3) = .do_ :: (([Token.ident (tyName t), .lbrace] ++
          c.stmtKinds t ++ [.semi, .rbrace]) ++ .semi :: .rbrace :: r) := by
        rw [h3]; simp [BTree.kinds, BTree.stmtKinds]
      have hq : (KL ts).drop (i + 3 + ((BTree.blk c).kinds t 0).length) = .semi :: .rbrace :: r :=
        fdrop_add h3
      refine ⟨x, [true], ?_, hxw⟩
      exact StmtBlockParse.BlkSeq.blockSemi hdo rfl (by simp [BTree.kinds])
        (by rwa [show n + 61 + 64 * m + 16 = n + 64 * m + 77 by omega] at hx) hq
        (StmtBlockParse.BlkSeq.nil _)
    · have hnb : b.isBlk = false := by simpa using hb
      obtain ⟨x, hst, hxw⟩ := stmt_seq t (N := n + 64 * m + 73) hnb h3
        (fun c u r' j hj hu => by
          obtain ⟨x, k, hx, hxw, hxk⟩ := IA b hs (n + 9 + c) 0 u r' j hj hu
          exact ⟨x, k, by rwa [show n + 9 + c + 64 * (m + 1) = n + 64 * m + 73 + c by omega]
            at hx, hxw, hxk⟩)
      obtain ⟨t0, r0, q, hd0, hh, hiq, hstq, ⟨r', hq⟩, hnil⟩ := hst
      refine ⟨x, [false], ?_, hxw⟩
      have hnil' : i + 3 + (b.stmtKinds t).length + 1 = q + 1 := hnil
      rw [hnil']
      exact StmtBlockParse.BlkSeq.stmt hd0 hh hiq hstq hq (StmtBlockParse.BlkSeq.nil _)
  have hr : (KL ts).drop (i + 3 + (b.stmtKinds t).length + 1) = .rbrace :: r :=
    fdrop_succ (fdrop_add h3)
  have hsl := StmtBlockParse.stmtList_blk hseq hr
  obtain ⟨lb, l, hbi⟩ := BlockParse.blockInstr_do_typed (T := sty t) h' hsl hr
  refine ⟨_, ?_, by rw [reloc_block t y lb l _ hyw]; rfl⟩
  rw [show n + 64 * (m + 1) + 16 = n + 64 * m + 77 + 1 + 2 by omega, hbi]
  simp; omega

/-- **Both claims at every size**, by strong induction. -/
theorem frun_b {ts : Array LToken} : ∀ m, ExprClaim t ts m ∧ BlockClaim t ts m
  | 0 => ⟨fun e hs => absurd hs (by have := size_pos e; omega),
      fun b hs => absurd hs (by have := size_pos b; omega)⟩
  | m + 1 =>
    have IH := frun_b (ts := ts) m
    have hA := exprClaim_step t m IH.1 IH.2
    ⟨hA, blockClaim_step t m hA IH.2⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse
