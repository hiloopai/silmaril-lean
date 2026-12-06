module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
import all Init.Data.Range.Basic

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse

/-- At level zero, every `Stops` token directly terminates an expression. -/
theorem frun_exprTail_stops {ts : Array LToken} {i n : Nat} {s : Nat}
    {lhs : Instr Loc} {k : Kind} {u : Token} {r : List Token}
    (h : (KL ts).drop i = u :: r) (hu : Stops 0 u) :
    frun (exprTail ts (n + 1) 0 false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = u :: r →
      frun (etBody ts n 0 s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    rcases hu with hm | ⟨q, bb, hq, hlt⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [etBody, frun_bind, hpk, htok]; rfl
    · simp only [etBody, frun_bind, hpk, htok, hq, hlt, ↓reduceIte]; rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n 0 s)) i =
      .ok ((lhs, k), i) := by
    rw [range_cons]
    rw [frun_forIn_cons, hstop 0 (lhs, k) i (by simpa using h)]
  simp only [frun_bind, hfor, frun_pure]

theorem frun_i32_lit {ts : Array LToken} {i n : Nat} {b : BitVec Silmaril.Wasm.IntType.i32.width} {u : Token}
    {r : List Token} (h : (KL ts).drop i = [.int (toString b.toInt.natAbs)] ++ u :: r)
    (hu : Stops 0 u) (hn : ¬ b.toInt < 0) :
    ∃ e, frun (expr ts (n + 2) 0 false) i =
      .ok ((e, .plain), i + 1) ∧
      relocInstr Loc.dummy e = litWax .i32 b := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_leaf (n := n) h
    (Or.inl ⟨toString b.toInt.natAbs, rfl, rfl⟩)
  have htail : (KL ts).drop (i + 1) = u :: r := fdrop_succ h
  refine ⟨mkI (.int (toString b.toInt.natAbs)) l, ?_, ?_⟩
  · simp only [expr, frun_bind, hs, hop, frun_exprTail_stops htail hu]
  · simp only [litWax]
    simp [hn]
    simp [signed, Silmaril.Wasm.Wax.Full.Decompile.Convert.mk, relocInstr, relocDesc, relocHints, mkI, Instr.ofDesc]
    rfl

theorem frun_i32_neg_lit {ts : Array LToken} {i n : Nat} {b : BitVec 32} {u : Token}
    {r : List Token} (h : (KL ts).drop i = i32NegLitKinds b ++ u :: r)
    (hu : Stops 0 u) (hn : b.toInt < 0) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + 2) ∧
      relocInstr Loc.dummy e = litWax .i32 b := by
  have h' : (KL ts).drop i = litKinds true (toString b.toInt.natAbs) ++ u :: r := by
    simpa [i32NegLitKinds, litKinds]
  obtain ⟨e, he, hl⟩ := frun_expr_lit (n := n) h' hu
  refine ⟨e, he, ?_⟩
  rw [hl]
  simp [LitAt, litWax, signed, hn]



end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse
