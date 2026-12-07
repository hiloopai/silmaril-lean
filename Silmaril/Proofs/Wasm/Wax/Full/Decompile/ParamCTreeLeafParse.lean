module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: a constant leaf at every precedence level, read by production `operand`

* `frun_exprTail_stops_at`: `exprTail` at minimum level `mp` stops at any `Stops mp` token. The
  merged `CTreeParse.frun_exprTail_stops` only covers `Stops 0`.
* `frun_operand_neg_at`: the production unary minus reads `- n` and stops at any `Stops 13`
  token, such as a binary operator of the enclosing tree.
* `frun_operand_paren_any`: the production parenthesized operand branch, `( e )`, for any inner
  expression that `expr` parses up to `)`.
* `frun_operand_leafKinds`: the four leaf shapes of `LexInt.leafKinds t p b`, each to
  `litWax t b` up to locations. These are a nonnegative `i32`, an unparenthesized negative
  `i32`, a parenthesized negative `i32`, and an `i64` ascription.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse

theorem frun_exprTail_stops_at {ts : Array LToken} {i n mp : Nat} {s : Nat}
    {lhs : Instr Loc} {k : Kind} {u : Token} {r : List Token}
    (h : (KL ts).drop i = u :: r) (hu : Stops mp u) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = u :: r →
      frun (etBody ts n mp s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    rcases hu with hm | ⟨q, bb, hq, hlt⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [etBody, frun_bind, hpk, htok]; rfl
    · simp only [etBody, frun_bind, hpk, htok, hq, hlt, ↓reduceIte]; rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n mp s)) i =
      .ok ((lhs, k), i) := by
    rw [range_cons]
    rw [frun_forIn_cons, hstop 0 (lhs, k) i (by simpa using h)]
  simp only [frun_bind, hfor, frun_pure]

theorem frun_expr_int_at {ts : Array LToken} {i n mp : Nat} {x : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = .int x :: u :: r) (hu : Stops mp u) :
    ∃ l, frun (expr ts (n + 2) mp false) i = .ok ((mkI (.int x) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_leaf (n := n) h (d := .int x) (Or.inl ⟨x, rfl, rfl⟩)
  exact ⟨l, by simp only [expr, frun_bind, hs, hop, frun_exprTail_stops_at (fdrop_succ h) hu]⟩

theorem frun_operand_neg_at {ts : Array LToken} {i n : Nat} {x : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = .minus :: .int x :: u :: r)
    (hu : Stops 13 u) :
    ∃ l₁ l₂ l₃, frun (operand ts (n + 3)) i =
      .ok ((mkI (.unOp ⟨.neg, l₁⟩ (mkI (.int x) l₂)) l₃, .plain), i + 2) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  obtain ⟨l, he⟩ := frun_expr_int_at (n := n) (fdrop_succ h) hu
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 2)
  refine ⟨lt.loc, l, sp, ?_⟩
  simp only [operand, frun_bind, hs, hpk, htok, ha, he, hsp, frun_pure]

theorem frun_operand_paren_any {ts : Array LToken} {i j n : Nat} {r₀ rest : List Token}
    {x : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .lparen :: r₀)
    (he : frun (expr ts n 0 false) (i + 1) = .ok ((x, k), j))
    (hj : (KL ts).drop j = .rparen :: rest) :
    frun (operand ts (n + 1)) i = .ok ((x, .plain), j + 1) := by
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨s1, hs1⟩ := frun_startPos ts (i + 1)
  obtain ⟨_, ha2, _⟩ := frun_advance hj
  simp only [operand, frun_bind, hs0, hpk, htok, ha, hs1, he, frun_peek hj, ha2]
  rfl

theorem reloc_neg (b : BitVec Silmaril.Wasm.IntType.i32.width) (hn : b.toInt < 0)
    (l₁ l₂ l₃ : Loc) :
    relocInstr Loc.dummy
        (mkI (.unOp ⟨.neg, l₁⟩ (mkI (.int (toString b.toInt.natAbs)) l₂)) l₃) =
      litWax .i32 b := by
  simp [litWax, signed, Silmaril.Wasm.Wax.Full.Decompile.Convert.mk,
    Silmaril.Wasm.Wax.Full.Decompile.Convert.L, Instr.noLoc, Instr.ofDesc,
    relocInstr, relocDesc, relocLocated, relocHints, mkI]
  split
  · rfl
  · omega

theorem reloc_nonneg (b : BitVec Silmaril.Wasm.IntType.i32.width) (hn : ¬ b.toInt < 0) (l : Loc) :
    relocInstr Loc.dummy (mkI (.int (toString b.toInt.natAbs)) l) = litWax .i32 b := by
  simp only [litWax]
  simp [hn]
  simp [signed, Silmaril.Wasm.Wax.Full.Decompile.Convert.mk, relocInstr, relocDesc, relocHints,
    mkI, Instr.ofDesc]
  rfl

theorem leafKinds_i32 (p : Nat) (b : BitVec Silmaril.Wasm.IntType.i32.width) :
    leafKinds .i32 p b =
      if decide (b.toInt < 0) && decide (12 < p) then
        .lparen :: .minus :: .int (toString b.toInt.natAbs) :: [.rparen]
      else if decide (b.toInt < 0) then [.minus, .int (toString b.toInt.natAbs)]
      else [.int (toString b.toInt.natAbs)] := by
  by_cases hn : b.toInt < 0 <;> by_cases hp : 12 < p <;>
    simp [leafKinds, leafParen, signedKinds, litNeg, litDigits, hn, hp]

theorem frun_operand_leafKinds (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width)
    {ts : Array LToken} {i n : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = leafKinds t p b ++ u :: r)
    (hu : leafParen t p b = false → Stops 13 u) :
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (leafKinds t p b).length) ∧
      relocInstr Loc.dummy x = litWax t b := by
  cases t with
  | i32 =>
    have hlp : leafParen .i32 p b = (decide (b.toInt < 0) && decide (12 < p)) := rfl
    rw [leafKinds_i32] at h ⊢
    by_cases hn : b.toInt < 0
    · by_cases hp : 12 < p
      · -- `( - n )`
        simp only [hn, hp, decide_true, Bool.and_self, ↓reduceIte, List.cons_append,
          List.nil_append] at h ⊢
        obtain ⟨e, he, hre⟩ := frun_i32_neg_lit (n := n + 1) (u := .rparen) (r := u :: r)
          (fdrop_succ h) (Or.inl (by simp)) hn
        have hj : (KL ts).drop (i + 1 + 2) = .rparen :: u :: r :=
          fdrop_succ (fdrop_succ (fdrop_succ h))
        refine ⟨e, ?_, hre⟩
        rw [frun_operand_paren_any (n := n + 5) h he hj]
        simp
      · -- `- n`
        have hs : Stops 13 u := hu (by simp [hlp, hn, hp])
        simp only [hn, hp, decide_true, decide_false, Bool.and_false, ↓reduceIte,
          Bool.false_eq_true, List.cons_append, List.nil_append] at h ⊢
        obtain ⟨l₁, l₂, l₃, hop⟩ := frun_operand_neg_at (n := n + 3) h hs
        exact ⟨_, hop, reloc_neg b hn l₁ l₂ l₃⟩
    · -- `n`
      simp only [hn, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append] at h ⊢
      obtain ⟨l, hop⟩ := frun_operand_leaf (n := n + 5) h (d := .int (toString b.toInt.natAbs))
        (Or.inl ⟨_, rfl, rfl⟩)
      exact ⟨_, hop, reloc_nonneg b hn l⟩
  | i64 =>
    change BitVec 64 at b
    have hk : leafKinds .i64 p b = i64LitKinds (decide (b.toInt < 0)) b := by
      show Token.lparen :: (signedKinds (w := 64) b ++ [.colon, .ident "i64", .rparen]) = _
      unfold signedKinds i64LitKinds litNeg litDigits
      cases decide (b.toInt < 0) <;> rfl
    rw [hk] at h ⊢
    by_cases hn : b.toInt < 0
    · have h' : (KL ts).drop i = .lparen :: .minus :: .int (toString b.toInt.natAbs) :: .colon ::
          .ident SType.i64.name :: .rparen :: u :: r := by
        simpa [i64LitKinds, hn, SType.name] using h
      obtain ⟨e, he, hre⟩ := frun_i64_signed_colon (n := n + 1) (fdrop_succ h')
      obtain ⟨l, hx⟩ := frun_operand_ascribed (n := n + 5) (t := .i64) h' he
        (fdrop_succ (fdrop_succ (fdrop_succ h')))
      refine ⟨mkI (.cast e (.ascribed SType.i64.full)) l, ?_, ?_⟩
      · simpa [i64LitKinds, hn] using hx
      · rw [reloc_ascribed_mkI, hre, show litWax .i64 b = ascribed .i64
          (signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs))) from rfl,
          decide_eq_true hn]
        rfl
    · have h' : (KL ts).drop i = .lparen :: .int (toString b.toInt.natAbs) :: .colon ::
          .ident SType.i64.name :: .rparen :: u :: r := by
        simpa [i64LitKinds, hn, SType.name] using h
      obtain ⟨e, he, hre⟩ := frun_i64_unsigned_colon (n := n + 3) (fdrop_succ h')
      obtain ⟨l, hx⟩ := frun_operand_ascribed (n := n + 5) (t := .i64) h' he
        (fdrop_succ (fdrop_succ h'))
      refine ⟨mkI (.cast e (.ascribed SType.i64.full)) l, ?_, ?_⟩
      · simpa [i64LitKinds, hn] using hx
      · rw [reloc_ascribed_mkI, hre, show litWax .i64 b = ascribed .i64
          (signed (decide (b.toInt < 0)) (.int (toString b.toInt.natAbs))) from rfl,
          decide_eq_false hn]
        rfl

theorem stops_mono {p q : Nat} {u : Token} (hpq : p ≤ q) (h : Stops p u) : Stops q u := by
  rcases h with hm | ⟨r, bb, hr, hlt⟩
  · exact Or.inl hm
  · exact Or.inr ⟨r, bb, hr, by omega⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse
