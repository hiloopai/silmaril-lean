module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Thms

/-! # Decompose tree tokens into a primary and a production operator tail -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

/-- Below postfix and infix precedence, the same kinds work for parser level zero. -/
theorem kinds_low (e : STree) (p : Nat) (hp : p ≤ 2) : e.kinds p = e.kinds 0 := by
  cases e with
  | bin o a b =>
    have hl : 5 ≤ binLvl o := by cases o <;> simp [binLvl]
    have hn : ¬binLvl o < p := by omega
    have h0 : ¬binLvl o < 0 := by omega
    simp [STree.kinds, stParenKinds, hn, h0]
  | «local» | blk | ite => rfl

/-- The node measure fits inside the token budget, even without optional parentheses. -/
theorem nodes_le_kinds : ∀ (e : STree) (p : Nat), e.nodeCount ≤ (e.kinds p).length
  | .local _, _ => le_rfl
  | .bin o a b, p => by
    have ha := nodes_le_kinds a (binLvl o)
    have hb := nodes_le_kinds b (binLvl o + 1)
    have hrecv := nodes_le_kinds a 13
    have harg := nodes_le_kinds b 2
    simp only [STree.kinds, stParenKinds, STree.nodeCount]
    split <;> split <;> simp <;> omega
  | .blk e, _ => by
    have he := nodes_le_kinds e 1
    simp only [STree.kinds, stBracedKinds, stParenKinds, STree.nodeCount]
    split <;> simp <;> omega
  | .ite c a b, _ => by
    have hc := nodes_le_kinds c 2
    have ha := nodes_le_kinds a 1
    have hb := nodes_le_kinds b 1
    simp only [STree.kinds, stBracedKinds, stParenKinds, STree.nodeCount]
    split <;> split <;> simp <;> omega

/-- A primary and its operator items. Entire `do` and `if` trees are primaries. -/
def splitExpr : Nat → STree → STree × Nat × List (Item STree)
  | p, .bin o a b =>
    if binLvl o < p then (.bin o a b, p, []) else
      let (head, level, items) := splitExpr (binLvl o) a
      (head, level, items ++ (if isRot o then [.getI (rotName o), .callI b] else [.binI o b]))
  | p, e => (e, p, [])

theorem kinds_split : ∀ (p : Nat) (e : STree),
    e.kinds p = (splitExpr p e).1.kinds (splitExpr p e).2.1 ++
      (splitExpr p e).2.2.flatMap (Item.kinds STree.kinds)
  | _, .local _ | _, .blk _ | _, .ite .. => by simp [splitExpr]
  | p, .bin o a b => by
    unfold splitExpr
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      have hd : decide (binLvl o < p) = false := decide_eq_false h
      simp only [STree.kinds, hd, stParenKinds, Bool.false_eq_true, ite_false]
      have ih := kinds_split (binLvl o) a
      cases o <;> simp_all [isRot, binLvl, Item.kinds]

theorem wax_split : ∀ (p : Nat) (e : STree),
    e.wax = (splitExpr p e).2.2.foldl (Item.apply STree.wax) (splitExpr p e).1.wax
  | _, .local _ | _, .blk _ | _, .ite .. => rfl
  | p, .bin o a b => by
    unfold splitExpr
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false, List.foldl_append]
      rw [← wax_split (binLvl o) a]
      cases o <;> rfl

theorem split_primary_le : ∀ (p : Nat) (e : STree), (splitExpr p e).1.nodeCount ≤ e.nodeCount
  | _, .local _ | _, .blk _ | _, .ite .. => le_rfl
  | p, .bin o a b => by
    unfold splitExpr
    split
    · exact le_rfl
    · have := split_primary_le (binLvl o) a
      simp [STree.nodeCount]; omega

theorem split_bin_primary_lt (p : Nat) (o : IntBinOp) (a b : STree) (h : ¬binLvl o < p) :
    (splitExpr p (.bin o a b)).1.nodeCount < (STree.bin o a b).nodeCount := by
  have := split_primary_le (binLvl o) a
  simp [splitExpr, h, STree.nodeCount]; omega

theorem split_items_lt : ∀ (p : Nat) (e : STree), ∀ it ∈ (splitExpr p e).2.2,
    ∀ b ∈ it.trees, b.nodeCount < e.nodeCount
  | _, .local _ | _, .blk _ | _, .ite .. => by simp [splitExpr]
  | p, .bin o a b => by
    unfold splitExpr
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      intro it hit c hc
      rw [List.mem_append] at hit
      rcases hit with hit | hit
      · have := split_items_lt _ a it hit c hc
        simp [STree.nodeCount]; omega
      · split at hit <;> simp at hit <;> rcases hit with rfl | rfl <;>
          simp_all [Item.trees, STree.nodeCount] <;> omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse
