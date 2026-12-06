module

public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import all Init.Data.Range.Basic
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Production `Parse.expr` consumes a non-negative i32 literal leaf exactly, with arbitrary token
locations and suffix, under an explicit fuel bound. -/
theorem expr_i32_lit {ts : Array LToken} {i n : Nat} {b : BitVec 32} {u : Token}
    {r : List Token} (h : (KL ts).drop i = i32LitKinds b ++ u :: r)
    (hu : Stops 0 u) (hn : ¬ b.toInt < 0) :
    ∃ e, frun (expr ts (n + 2) 0 false) i =
      .ok ((e, .plain), i + 1) ∧
      relocInstr Loc.dummy e = litWax .i32 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i32_lit h hu hn

/-! The signed leaf uses the same arbitrary cursor and suffix contract. -/
theorem expr_i32_neg_lit {ts : Array LToken} {i n : Nat} {b : BitVec 32} {u : Token}
    {r : List Token} (h : (KL ts).drop i = i32NegLitKinds b ++ u :: r)
    (hu : Stops 0 u) (hn : b.toInt < 0) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + 2) ∧
      relocInstr Loc.dummy e = litWax .i32 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i32_neg_lit h hu hn

/-- Production `Parse.expr` consumes a literal immediately before the parenthesized ascription
colon, leaving the colon and arbitrary suffix for the enclosing operand branch. -/
theorem expr_leaf_colon {ts : Array LToken} {i n mp : Nat} {t : Token} {r : List Token}
    {d : InstrDesc Loc} (h : (KL ts).drop i = t :: .colon :: r)
    (ht : (∃ x, t = .int x ∧ d = .int x) ∨
      (∃ bs, t = .string bs ∧ d = .string none bs)) :
    ∃ l, frun (expr ts (n + 2) mp false) i =
      .ok ((mkI d l, .plain), i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_expr_leaf_colon h ht

/-- A nonnegative i64 literal prefix before the enclosing ascription colon. -/
theorem expr_i64_unsigned_colon {ts : Array LToken} {i n : Nat} {b : BitVec 64}
    {r : List Token} (h : (KL ts).drop i = .int (toString b.toInt.natAbs) :: .colon :: r) :
    ∃ e, frun (expr ts (n + 2) 0 false) i =
      .ok ((e, .plain), i + 1) ∧
      relocInstr Loc.dummy e = Convert.mk (.int (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i64_unsigned_colon h

/-- A signed i64 literal prefix before the enclosing ascription colon. -/
theorem expr_i64_signed_colon {ts : Array LToken} {i n : Nat} {b : BitVec 64}
    {r : List Token}
    (h : (KL ts).drop i = .minus :: .int (toString b.toInt.natAbs) :: .colon :: r) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + 2) ∧
      relocInstr Loc.dummy e = signed true (.int (toString b.toInt.natAbs)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i64_signed_colon h

/-- The production parenthesized-ascription operand, from any inner body that production `expr`
parses at fuel `n` up to the ascription colon. Locations and suffix are arbitrary. -/
theorem operand_ascribed {ts : Array LToken} {i j n : Nat} {t : SType}
    {r₀ r : List Token} {e : Instr Loc} {k : Kind}
    (h₀ : (KL ts).drop i = .lparen :: r₀)
    (he : frun (expr ts n 0 false) (i + 1) = .ok ((e, k), j))
    (hj : (KL ts).drop j = .colon :: .ident t.name :: .rparen :: r) :
    ∃ l, frun (operand ts (n + 1)) i =
      .ok ((mkI (.cast e (.ascribed t.full)) l, .plain), j + 3) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_operand_ascribed h₀ he hj

/-- The same ascription as a whole expression, stopped by any level-zero terminator. -/
theorem expr_ascribed {ts : Array LToken} {i j n mp : Nat} {t : SType}
    {r₀ r : List Token} {u : Token} {e : Instr Loc} {k : Kind}
    (h₀ : (KL ts).drop i = .lparen :: r₀)
    (he : frun (expr ts n 0 false) (i + 1) = .ok ((e, k), j))
    (hj : (KL ts).drop j = .colon :: .ident t.name :: .rparen :: u :: r) (hu : Stops 0 u) :
    ∃ l, frun (expr ts (n + 2) mp false) i =
      .ok ((mkI (.cast e (.ascribed t.full)) l, .plain), j + 3) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_expr_ascribed h₀ he hj hu

/-- Relocating a parsed ascription ascribes the relocated body. -/
theorem reloc_ascribed_mkI (t : SType) (e : Instr Loc) (l : Loc) :
    relocInstr Loc.dummy (mkI (.cast e (.ascribed t.full)) l) =
      ascribed t.full (relocInstr Loc.dummy e) := by
  cases t <;> rfl

/-- Production `Parse.expr` consumes a parenthesized, ascribed i64 literal (signed or not)
exactly, with arbitrary token locations and suffix, under an explicit fuel bound. -/
theorem expr_i64_lit {ts : Array LToken} {i n : Nat} {b : BitVec 64} {u : Token}
    {r : List Token} (h : (KL ts).drop i = i64LitKinds (decide (b.toInt < 0)) b ++ u :: r)
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (n + 6) 0 false) i =
      .ok ((e, .plain), i + (i64LitKinds (decide (b.toInt < 0)) b).length) ∧
      relocInstr Loc.dummy e = litWax .i64 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i64_lit h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
