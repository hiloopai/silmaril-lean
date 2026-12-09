module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxParse.Split

/-! # Extended-stop operator tails for nested source trees -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

variable {α : Type}

private theorem headTok_append (K : Nat → α → List Token) (u : Token)
    (xs ys : List (Item α)) : headTok K u (xs ++ ys) = headTok K (headTok K u ys) xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact headTok_cons K u _ x (xs ++ ys)

private theorem chainOkExt_append (K : Nat → α → List Token) (p : Nat) (u : Token) :
    ∀ xs ys : List (Item α), ChainOkExt K p (headTok K u ys) xs →
      ChainOkExt K p u ys → ChainOkExt K p u (xs ++ ys)
  | [], _, _, hy => hy
  | .binI o b :: xs, ys, ⟨hlevel, hrot, hstop, hx⟩, hy =>
      ⟨hlevel, hrot, (headTok_append K u xs ys).symm ▸ hstop,
        chainOkExt_append K p u xs ys hx hy⟩
  | .getI x :: xs, ys, ⟨⟨b, r, hr⟩, hx⟩, hy =>
      ⟨⟨b, r ++ ys, by simp [hr]⟩, chainOkExt_append K p u xs ys hx hy⟩
  | .callI _ :: xs, ys, hx, hy => chainOkExt_append K p u xs ys hx hy
  | .callL _ _ :: xs, ys, ⟨hplain, hx⟩, hy =>
      ⟨hplain, chainOkExt_append K p u xs ys hx hy⟩

private theorem chainOkExt_lower (K : Nat → α → List Token) {p q : Nat} (hpq : p ≤ q)
    (u : Token) : ∀ xs, ChainOkExt K q u xs → ChainOkExt K p u xs
  | [], _ => trivial
  | .binI _ _ :: xs, ⟨hlevel, hrot, hstop, hx⟩ =>
      ⟨hpq.trans hlevel, hrot, hstop, chainOkExt_lower K hpq u xs hx⟩
  | .getI _ :: xs, ⟨hcall, hx⟩ => ⟨hcall, chainOkExt_lower K hpq u xs hx⟩
  | .callI _ :: xs, hx => chainOkExt_lower K hpq u xs hx
  | .callL _ _ :: xs, ⟨hplain, hx⟩ => ⟨hplain, chainOkExt_lower K hpq u xs hx⟩

/-- Any possible nonrotation RHS ends at this follower. This also permits a rotation receiver
at level 13 to end before `.rotl` or `.rotr`: its own items cannot contain an infix. -/
private def StopsAbove (p : Nat) (u : Token) : Prop :=
  ∀ l, p ≤ l → l ≤ 10 → StopsExt (l + 1) u

private theorem binLvl_le_of_nonrot (o : IntBinOp) (hr : isRot o = false) : binLvl o ≤ 10 := by
  cases o <;> simp_all [isRot, binLvl]

private theorem binLvl_eq_of_rot (o : IntBinOp) (hr : isRot o = true) : binLvl o = 13 := by
  cases o <;> simp_all [isRot, binLvl]

private theorem stopsAbove_binTok (o : IntBinOp) (hr : isRot o = false) :
    StopsAbove (binLvl o) (binTok o) := by
  intro l hl _
  have hop : ∃ b, binOpOf? (binTok o) = some (binLvl o, b) := by
    cases o <;> (rename_i s; cases s) <;> simp_all [isRot, binTok, binLvl, binOpOf?]
  obtain ⟨b, hb⟩ := hop
  exact .inl (.inr ⟨binLvl o, b, hb, Nat.lt_succ_of_le hl⟩)

private theorem chainOkExt_split_above : ∀ (p : Nat) (e : STree) (u : Token),
    StopsAbove p u → ChainOkExt STree.kinds p u (splitExpr p e).2.2
  | _, .local _, _, _ | _, .blk _, _, _ | _, .ite .., _, _ => trivial
  | p, .bin o a b, u, hu => by
    by_cases h : binLvl o < p
    · simp [splitExpr, h, ChainOkExt]
    · have hp : p ≤ binLvl o := Nat.le_of_not_gt h
      simp only [splitExpr, h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply chainOkExt_append
        · exact chainOkExt_lower STree.kinds hp _ _
            (chainOkExt_split_above (binLvl o) a (binTok o) (stopsAbove_binTok o hr))
        · exact ⟨hp, hr, hu (binLvl o) hp (binLvl_le_of_nonrot o hr), trivial⟩
      | true =>
        simp only [ite_true]
        apply chainOkExt_append
        · exact chainOkExt_lower STree.kinds hp _ _
            (chainOkExt_split_above (binLvl o) a .dot (by
              have h13 := binLvl_eq_of_rot o hr
              intro l hl hl'
              omega))
        · exact ⟨⟨b, [], rfl⟩, trivial⟩

/-- `splitExpr` satisfies the production operator-loop condition at every extended stop. -/
theorem chainOkExt_split (p : Nat) (e : STree) (u : Token) (hu : StopsExt p u) :
    ChainOkExt STree.kinds p u (splitExpr p e).2.2 :=
  chainOkExt_split_above p e u (fun _ hl _ =>
    ExprStopExt.stopsExt_mono (hl.trans (Nat.le_succ _)) hu)

/-- At the tail checkpoint, an identifier operand is followed by a token that leaves it a local. -/
theorem identEnd_head_ext (p : Nat) (u : Token) (hu : StopsExt p u) :
    ∀ items : List (Item STree), IdentEnd (headTok STree.kinds u items)
  | [] => by
    change IdentEnd u
    rcases hu with (hc | ⟨q, b, hb, _⟩) | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [IdentEnd]
    · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst u <;> simp [binOpOf?] at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [IdentEnd]
  | .binI o _ :: _ => by
    cases o <;> (rename_i s; cases s) <;> simp [headTok, Item.kinds, binTok, IdentEnd]
  | .getI _ :: _ | .callI _ :: _ | .callL _ _ :: _ => by simp [headTok, Item.kinds, IdentEnd]

/-- Expose the actual lookahead token at the primary-to-tail checkpoint. -/
theorem tailKinds_cons (K : Nat → α → List Token) (u : Token) (r : List Token) :
    ∀ items : List (Item α), ∃ rest,
      items.flatMap (Item.kinds K) ++ u :: r = headTok K u items :: rest
  | [] => ⟨r, rfl⟩
  | it :: items => by
    obtain ⟨t, ts, ht⟩ := item_kinds_cons K it
    exact ⟨ts ++ items.flatMap (Item.kinds K) ++ u :: r, by simp [ht, headTok, List.append_assoc]⟩

/-- A nonempty operator tail always moves the cursor strictly forward. -/
theorem tailKinds_pos (K : Nat → α → List Token) {items : List (Item α)} (hne : items ≠ []) :
    0 < (items.flatMap (Item.kinds K)).length := by
  cases items with
  | nil => contradiction
  | cons it items =>
    obtain ⟨t, ts, ht⟩ := item_kinds_cons K it
    simp [ht]

/-- Parse the split tail, with a recursive expression cursor for strictly smaller RHS trees.
A consuming tail reports `.plain` or `.call`, even after an initial block operand. -/
theorem frun_splitExpr_tail {ts : Array LToken} (e : STree) (N : Nat)
    (hArg : ∀ {m i : Nat} {b : STree} {rest : List Token} {x : Instr Loc} {k : Kind},
      (KL ts).drop i = b.kinds 0 ++ .rparen :: rest →
      frun (expr ts m 0 false) i = .ok ((x, k), i + (b.kinds 0).length) →
      frun (argList ts (m + 1)) i = .ok ([x], i + (b.kinds 0).length + 1))
    (IH : ∀ b : STree, b.nodeCount < e.nodeCount → ∀ c p' v rest i, p' ≤ 13 →
      (KL ts).drop i = b.kinds p' ++ v :: rest → StopsExt p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (b.kinds p').length) ∧
        relocInstr Loc.dummy x = b.wax)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (u : Token) (r : List Token) (i : Nat)
    (h : (KL ts).drop i = (splitExpr p e).2.2.flatMap (Item.kinds STree.kinds) ++ u :: r)
    (hu : StopsExt p u) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + ((splitExpr p e).2.2.flatMap (Item.kinds STree.kinds)).length) ∧
      relocInstr Loc.dummy x = (splitExpr p e).2.2.foldl (Item.apply STree.wax)
        (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call ∨ ((splitExpr p e).2.2 = [] ∧ k' = k)) := by
  by_cases hnil : (splitExpr p e).2.2 = []
  · have hstop : (KL ts).drop i = u :: r := by simpa [hnil] using h
    refine ⟨lhs, k, ?_, ?_, .inr (.inr ⟨hnil, rfl⟩)⟩
    · simpa [hnil] using ExprStopExt.exprTail_stopsExt (n := N + 1) (s := s)
        (lhs := lhs) (k := k) hstop hu
    · simp [hnil]
  · obtain ⟨x, k', hx, hw, hk⟩ := ExprStopExt.frun_exprTail_items_any_ext STree.kinds STree.wax
      (fun b => kinds_low b 2 (by decide)) (fun {_ _ _ _ _ _} => hArg)
      (fun b => b.nodeCount < e.nodeCount) N IH p s lhs .plain _ u r i h
      (chainOkExt_split p e u hu) hu (split_items_lt p e) (.inl rfl)
    have hj : i + ((splitExpr p e).2.2.flatMap (Item.kinds STree.kinds)).length ≠ i := by
      have := tailKinds_pos STree.kinds hnil
      omega
    exact ⟨x, k', ExprTailKind.exprTail_kind_of_ne hx hj k, hw,
      hk.elim .inl (fun hc => .inr (.inl hc))⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse
