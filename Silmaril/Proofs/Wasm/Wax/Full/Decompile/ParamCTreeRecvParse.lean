module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs

@[expose] public section

/-! # Proofs: constant rotate receivers

`frun_operand_recvKinds`: production `operand` reads a constant receiver `recvKinds t b` (always
parenthesized) as `litWax t b`, before any token. The negative `i32` and `i64` receivers are
`leafKinds` at a parenthesizing level (`CTreeLeafParse.operand_leafKinds`). The nonnegative
`i32` receiver `( n )` goes through `CTreeLeafParse.operand_paren_any` and
`CTreeParse.expr_i32_lit`, stopped at `)`. Only public headers are used.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem frun_operand_recvKinds {ts : Array LToken} {i n : Nat} {t : Silmaril.Wasm.IntType}
    {b : BitVec t.width} {u : Token} {r : List Token}
    (h : (KL ts).drop i = recvKinds t b ++ u :: r) :
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (recvKinds t b).length) ∧
      relocInstr Loc.dummy x = litWax t b := by
  cases t with
  | i64 =>
    exact CTreeLeafParse.operand_leafKinds .i64 Render.pPostfix b h (fun hp => by
      simp [leafParen] at hp)
  | i32 =>
    by_cases hn : b.toInt < 0
    · have hk : recvKinds .i32 b = leafKinds .i32 13 b := by
        show _ = (if leafParen .i32 13 b then _ else _)
        have : leafParen .i32 13 b = true := by
          show (decide ((b : BitVec 32).toInt < 0) && decide (12 < 13)) = true
          simp [hn]
        rw [this]; rfl
      rw [hk] at h ⊢
      exact CTreeLeafParse.operand_leafKinds .i32 13 b h (fun hp => by
        have : leafParen .i32 13 b = true := by
          show (decide ((b : BitVec 32).toInt < 0) && decide (12 < 13)) = true
          simp [hn]
        rw [this] at hp; cases hp)
    · have hk : recvKinds .i32 b = [.lparen, .int (toString b.toInt.natAbs), .rparen] := by
        show Token.lparen :: (signedKinds (w := 32) b ++ [.rparen]) = _
        have : litNeg (w := 32) b = false := decide_eq_false hn
        simp only [signedKinds, this, litDigits, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          List.cons_append]
        rfl
      rw [hk] at h ⊢
      have h1 : (KL ts).drop (i + 1) = CTreeParse.i32LitKinds b ++ .rparen :: u :: r := by
        rw [fdrop_succ h]; rfl
      obtain ⟨e, he, hre⟩ := CTreeParse.expr_i32_lit (n := n + 3) h1 (Or.inl (by simp)) hn
      have hj : (KL ts).drop (i + 1 + 1) = .rparen :: u :: r := fdrop_succ h1
      exact ⟨e, CTreeLeafParse.operand_paren_any (n := n + 5) h he hj, hre⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse
