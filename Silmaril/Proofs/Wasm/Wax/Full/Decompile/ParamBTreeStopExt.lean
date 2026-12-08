module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprStopExt
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockParse
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: `BTree` expressions read up to a `StopsExt` follower

`EBlockParse.ExprClaim` (#9515) with the follower predicate `Stops p u` widened to `StopsExt p u`.
Operands recurse into this claim, since the last operand of a chain ends at the outer follower.
Blocks are `EBlockParse.frun_b`'s `BlockClaim` unchanged (a block body ends at `;`). The chain
condition is `ChainOkExt` (`chainExt_split`), the operator loop is
`ExprStopExt.frun_exprTail_items_any_ext`, and the final stop is `ExprStopExt.exprTail_stopsExt`.
All other helpers are `EBlockParse`'s, read-only.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeStopExt

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse

variable (t : IntType)

/-! ## The chain condition up to a `StopsExt` follower -/

/-- `EBlockParse.StopsAbove` with `StopsExt`. -/
def StopsAboveExt (p : Nat) (u : Token) : Prop := ∀ l, p ≤ l → l ≤ 10 → StopsExt (l + 1) u

theorem stopsAboveExt_of (p : Nat) (u : Token) (h : StopsExt p u) : StopsAboveExt p u :=
  fun l hl _ => stopsExt_mono (by omega) h

theorem stopsAboveExt_of_stopsAbove {p : Nat} {u : Token} (h : StopsAbove p u) :
    StopsAboveExt p u :=
  fun l hl hl' => stopsExt_of_stops (h l hl hl')

theorem chainExt_split : ∀ (p : Nat) (e : BTree) (u : Token), StopsAboveExt p u →
    ChainOkExt (BTree.kinds t) p u (split p e).2.2
  | p, .local k, u, _ => trivial
  | p, .blk _, u, _ => trivial
  | p, .bin o a b, u, hu => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, ChainOkExt]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine chainOkExt_append (BTree.kinds t) p u _ _ ?_ ?_
        · exact chainOkExt_mono (BTree.kinds t) (by omega) _ _
            (chainExt_split (binLvl o) a _ (stopsAboveExt_of_stopsAbove (stopsAbove_binTok o hr)))
        · exact ⟨by omega, hr, hu (binLvl o) (by omega) (binLvl_le o hr), trivial⟩
      | true =>
        simp only [ite_true]
        refine chainOkExt_append (BTree.kinds t) p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
        have h13 : binLvl o = 13 := by cases o <;> simp_all [isRot, binLvl]
        rw [h13]
        exact chainOkExt_mono (BTree.kinds t) (by omega) _ _
          (chainExt_split 13 a _ (fun l hl hl' => by omega))

theorem identEnd_head_ext (p : Nat) (u : Token) (hu : StopsExt p u) :
    ∀ items : List (Item BTree), IdentEnd (headTok (BTree.kinds t) u items)
  | [] => by
    rcases hu with hs | hd
    · exact identEnd_head t p u hs []
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [IdentEnd, headTok]
  | it :: its => by
    obtain ⟨t', rr, ht⟩ := item_kinds_cons (BTree.kinds t) it
    have : headTok (BTree.kinds t) u (it :: its) = headTok (BTree.kinds t) .semi (it :: its) :=
      headTok_cons _ _ _ _ _
    rw [this]
    exact identEnd_head t 0 .semi (Or.inl (by simp)) (it :: its)

/-! ## The claim -/

/-- `EBlockParse.ExprClaim` with a `StopsExt` follower. -/
def ExprClaimExt (ts : Array LToken) (m : Nat) : Prop :=
  ∀ e : BTree, e.size ≤ m → ∀ (n p : Nat) (u : Token) (r : List Token) (i : Nat),
    (KL ts).drop i = e.kinds t p ++ u :: r → StopsExt p u →
    ∃ x k, frun (expr ts (n + 64 * m) p false) i = .ok ((x, k), i + (e.kinds t p).length) ∧
      relocInstr Loc.dummy x = e.wax t ∧ (e.lead = false → k = .plain ∨ k = .call)

theorem exprClaimExt_step {ts : Array LToken} (m : Nat) (IA : ExprClaimExt t ts m)
    (IB : EBlockParse.BlockClaim t ts m) : ExprClaimExt t ts (m + 1) := by
  intro e hs n p u r i h hu
  -- the unparenthesized case, at any level where `e` needs no parentheses
  have U : ∀ n' p' u' r' i', (KL ts).drop i' = e.kinds t p' ++ u' :: r' → StopsExt p' u' →
      (∀ o a b, e = .bin o a b → ¬ binLvl o < p') →
      ∃ x k, frun (expr ts (n' + 64 * m + 40) p' false) i' =
          .ok ((x, k), i' + (e.kinds t p').length) ∧ relocInstr Loc.dummy x = e.wax t ∧
          (e.lead = false → k = .plain ∨ k = .call) := by
    intro n' p' u' r' i' h' hu' hnp
    have hk := kinds_split t p' e
    have hw := wax_split t p' e
    have hch := chainExt_split t p' e u' (stopsAboveExt_of p' u' hu')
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
        (KL ts).drop j = b.kinds t p'' ++ v :: rest → StopsExt p'' v →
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
          (identEnd_head_ext t p' u' hu' _)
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
          (Or.inl (Or.inl (by simp)))
        rw [show n' + 38 + 64 * m = n' + 64 * m + 38 by omega] at hx
        refine ⟨x, .plain, ?_, hxw, Or.inl rfl⟩
        have hj := fdrop_add hin
        have hd' : (KL ts).drop i' = .lparen :: ((BTree.bin o a b).kinds t 0 ++ .rparen ::
            ((split p' e).2.2.flatMap (Item.kinds (BTree.kinds t)) ++ u' :: r')) := by
          rw [hd]; simp
        rw [CTreeLeafParse.operand_paren_any hd' hx hj]
        simp; omega
    -- the operator loop
    obtain ⟨x, k', hx, hxw, hk'⟩ := ExprStopExt.frun_exprTail_items_any_ext (BTree.kinds t)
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
    obtain ⟨x, kx, hx, hxw, _⟩ := U (n + 22) 0 .rparen (u :: r) (i + 1) hin
      (Or.inl (Or.inl (by simp))) (fun o' a' b' _ hl => by omega)
    have hop := CTreeLeafParse.operand_paren_any (n := n + 22 + 64 * m + 40) h' hx (fdrop_add hin)
    obtain ⟨s0, hs0⟩ := frun_startPos ts i
    have hend : (KL ts).drop (i + 1 + ((BTree.bin o a b).kinds t 0).length + 1) = u :: r :=
      fdrop_succ (fdrop_add hin)
    refine ⟨x, .plain, ?_, hxw, fun _ => Or.inl rfl⟩
    rw [show n + 64 * (m + 1) = (n + 22 + 64 * m + 40 + 1) + 1 by omega, frun_expr_unfold]
    simp only [frun_bind, hs0, hop]
    rw [ExprStopExt.exprTail_stopsExt hend hu]
    simp; omega
  · have hnp : ∀ o a b, e = .bin o a b → ¬ binLvl o < p :=
      fun o a b he hl => hp ⟨o, a, b, he, hl⟩
    obtain ⟨x, k, hx, hxw, hk⟩ := U (n + 24) p u r i h hu hnp
    exact ⟨x, k, by rwa [show n + 24 + 64 * m + 40 = n + 64 * (m + 1) by omega] at hx, hxw, hk⟩

/-- **The claim at every size**, by induction, with blocks from `EBlockParse.frun_b`. -/
theorem exprClaimExt_all {ts : Array LToken} : ∀ m, ExprClaimExt t ts m
  | 0 => fun e hs => absurd hs (by have := size_pos e; omega)
  | m + 1 => exprClaimExt_step t m (exprClaimExt_all m) (frun_b t m).2

/-- **A `BTree` read up to a `StopsExt` follower**, at fuel `n + 64 * e.size`. -/
theorem frun_expr_bTree_ext {ts : Array LToken} (e : BTree) (n p : Nat) (u : Token)
    (r : List Token) (i : Nat) (h : (KL ts).drop i = e.kinds t p ++ u :: r) (hu : StopsExt p u) :
    ∃ x k, frun (expr ts (n + 64 * e.size) p false) i = .ok ((x, k), i + (e.kinds t p).length) ∧
      relocInstr Loc.dummy x = e.wax t ∧ (e.lead = false → k = .plain ∨ k = .call) :=
  exprClaimExt_all t e.size e (le_refl _) n p u r i h hu

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeStopExt
