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
theorem frun_exprTail_stops {ts : Array LToken} {i n mp : Nat} {s : Nat}
    {lhs : Instr Loc} {k : Kind} {u : Token} {r : List Token}
    (h : (KL ts).drop i = u :: r) (hu : Stops 0 u) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = u :: r →
      frun (etBody ts n mp s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    rcases hu with hm | ⟨q, bb, hq, hlt⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [etBody, frun_bind, hpk, htok]; rfl
    · have hlt' : q < mp := by omega
      simp only [etBody, frun_bind, hpk, htok, hq, hlt', ↓reduceIte]; rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n mp s)) i =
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

theorem frun_expr_leaf_stops {ts : Array LToken} {i n mp : Nat}
    {t u : Token} {r : List Token} (h : (KL ts).drop i = t :: u :: r)
    (hu : Stops 0 u) {d : InstrDesc Loc}
    (ht : (∃ x, t = .int x ∧ d = .int x) ∨
      (∃ bs, t = .string bs ∧ d = .string none bs)) :
    ∃ l, frun (expr ts (n + 2) mp false) i =
      .ok ((mkI d l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_leaf (n := n) h ht
  refine ⟨l, ?_⟩
  simp only [expr, frun_bind, hs, hop,
    frun_exprTail_stops (mp := mp) (fdrop_succ h) hu]

/-- The enclosing parenthesized-ascription branch stops an inner expression at `:`. -/
theorem frun_exprTail_colon {ts : Array LToken} {i n mp : Nat} {s : Nat}
    {lhs : Instr Loc} {k : Kind} {r : List Token}
    (h : (KL ts).drop i = .colon :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = .colon :: r →
      frun (etBody ts n mp s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    simp only [etBody, frun_bind, hpk, htok]
    rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n mp s)) i =
      .ok ((lhs, k), i) := by
    rw [range_cons]
    rw [frun_forIn_cons, hstop 0 (lhs, k) i (by simpa using h)]
  simp only [frun_bind, hfor, frun_pure]

theorem frun_expr_leaf_colon {ts : Array LToken} {i n mp : Nat}
    {t : Token} {r : List Token} (h : (KL ts).drop i = t :: .colon :: r)
    {d : InstrDesc Loc}
    (ht : (∃ x, t = .int x ∧ d = .int x) ∨
      (∃ bs, t = .string bs ∧ d = .string none bs)) :
    ∃ l, frun (expr ts (n + 2) mp false) i =
      .ok ((mkI d l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_leaf (n := n) h ht
  refine ⟨l, ?_⟩
  simp only [expr, frun_bind, hs, hop,
    frun_exprTail_colon (mp := mp) (fdrop_succ h)]

theorem frun_operand_neg_colon {ts : Array LToken} {i n : Nat} {x : String}
    {r : List Token} (h : (KL ts).drop i =
      .minus :: .int x :: .colon :: r) :
    ∃ l₁ l₂ l₃, frun (operand ts (n + 3)) i =
      .ok ((mkI (.unOp ⟨.neg, l₁⟩ (mkI (.int x) l₂)) l₃, .plain), i + 2) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨l, he⟩ := frun_expr_leaf_colon (n := n) (mp := 13)
    (fdrop_succ h) (d := .int x) (Or.inl ⟨x, rfl, rfl⟩)
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 2)
  refine ⟨lt.loc, l, sp, ?_⟩
  simp only [operand, frun_bind, hs, hpk, htok, ha, he, hsp, frun_pure]

theorem frun_i64_unsigned_colon {ts : Array LToken} {i n : Nat}
    {b : BitVec 64} {r : List Token}
    (h : (KL ts).drop i = .int (toString b.toInt.natAbs) :: .colon :: r) :
    ∃ e, frun (expr ts (n + 2) 0 false) i =
      .ok ((e, .plain), i + 1) ∧
      relocInstr Loc.dummy e = Convert.mk (.int (toString b.toInt.natAbs)) := by
  obtain ⟨l, he⟩ := frun_expr_leaf_colon (n := n) (mp := 0) h
    (d := .int (toString b.toInt.natAbs)) (Or.inl ⟨_, rfl, rfl⟩)
  refine ⟨mkI (.int (toString b.toInt.natAbs)) l, he, ?_⟩
  simp [Silmaril.Wasm.Wax.Full.Decompile.Convert.mk, relocInstr, relocDesc, relocHints, mkI,
    Instr.ofDesc, Instr.noLoc]

theorem frun_i64_signed_colon {ts : Array LToken} {i n : Nat}
    {b : BitVec 64} {r : List Token}
    (h : (KL ts).drop i = .minus :: .int (toString b.toInt.natAbs) :: .colon :: r) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + 2) ∧
      relocInstr Loc.dummy e = signed true (.int (toString b.toInt.natAbs)) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l₁, l₂, l₃, hop⟩ := frun_operand_neg_colon (n := n) h
  have htail : (KL ts).drop (i + 2) = .colon :: r := fdrop_succ (fdrop_succ h)
  refine ⟨mkI (.unOp ⟨.neg, l₁⟩ (mkI (.int (toString b.toInt.natAbs)) l₂)) l₃, ?_, ?_⟩
  · simp only [expr, frun_bind, hs, hop, frun_exprTail_colon htail]
  · simp [signed, Silmaril.Wasm.Wax.Full.Decompile.Convert.mk,
      Silmaril.Wasm.Wax.Full.Decompile.Convert.L, Instr.noLoc, Instr.ofDesc,
      relocInstr, relocDesc, relocLocated, relocHints, mkI, Located.noLoc]


end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse
