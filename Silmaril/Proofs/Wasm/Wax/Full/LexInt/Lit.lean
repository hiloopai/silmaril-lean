module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs

@[expose] public section

/-! # Proofs: render and lex a constant leaf

* `render_signed`, `render_litWax`: the production renderer prints `litWax t b` as
  `leafText t p b`. The unary minus never needs inner parentheses, because the digits start with
  a digit (`not_sign_prefix`).
* `seg_signed`: an optional `-` then decimal digits, followed by any `IntStop` scalar, is read as
  `signedKinds`. The `-` is a fixed spelling followed by a digit (`noLonger_digit`), and the digits
  are `LexInt.step_int`. This is the reusable piece.
* `seg_lit`: the whole leaf, before a `LeafFollow` scalar, built from `seg_signed` and the
  parenthesis, `:` and `i64` steps.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed seg_rparen seg_space)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg (sfixed sident sspaces)

/-! ## Rendering -/

theorem not_sign_prefix (m : Nat) (c : Char) (hc : c.isDigit = false) :
    ¬ [c] <+: Nat.toDigits 10 m := by
  obtain ⟨d, r, h⟩ : ∃ d r, Nat.toDigits 10 m = d :: r := by
    cases h : Nat.toDigits 10 m with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons d r => exact ⟨d, r, rfl⟩
  have hd : d.isDigit = true :=
    Nat.isDigit_of_mem_toDigits (b := 10) (n := m) (by decide) (by decide) (by rw [h]; simp)
  rw [h]
  rintro ⟨u, hu⟩
  simp only [List.singleton_append, List.cons.injEq] at hu
  rw [← hu.1, hc] at hd
  cases hd

set_option linter.unusedSimpArgs false in
theorem render_signed (n p : Nat) (neg : Bool) (m : Nat) :
    Render.expr n p (signed neg (.int (toString m))) =
      .ok (String.ofList (if neg && decide (12 < p) then
        '(' :: (((if neg then ['-'] else []) ++ (toString m).toList) ++ [')'])
      else (if neg then ['-'] else []) ++ (toString m).toList)) := by
  have h1 := not_sign_prefix m '-' (by decide)
  have h2 := not_sign_prefix m '+' (by decide)
  have h3 := not_sign_prefix m '!' (by decide)
  cases neg <;>
    simp [signed, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc, Decompile.Convert.L,
      Located.noLoc, Render.expr, Render.desc, Render.paren, Render.unOp, Render.pUnary, bind,
      Except.bind, pure, Except.pure, h1, h2, h3, Nat.repr_eq_ofList_toDigits]
  split <;> (rw [← String.toList_inj]; simp)

set_option linter.unusedSimpArgs false in
theorem render_litWax (n p : Nat) : ∀ (t : Silmaril.Wasm.IntType) (b : BitVec t.width),
    Render.expr n p (litWax t b) = .ok (String.ofList (leafText t p b))
  | .i32, b => render_signed n p (litNeg b) b.toInt.natAbs
  | .i64, b => by
    have h := render_signed n Render.pAssign (litNeg b) b.toInt.natAbs
    rw [show (litNeg b && decide (12 < Render.pAssign)) = false by
      simp [Render.pAssign]] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [litWax, ascribed, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr,
      Render.desc]
    rw [show decide (b.toInt < 0) = litNeg b from rfl, h]
    simp only [Render.valType, bind, Except.bind, pure, Except.pure, toString, leafText,
      signedChars, litDigits]
    congr 1
    rw [← String.toList_inj]
    simp [Nat.repr_eq_ofList_toDigits]

/-! ## Lexing -/

section Lex

variable {src : LexSource} {pre post : List Char}

theorem digits_cons {w : Nat} (b : BitVec w) :
    ∃ d0 ds, (litDigits b).toList = d0 :: ds ∧ isDigit d0 = true := by
  have hds := decRun_toString b.toInt.natAbs
  cases h : (litDigits b).toList with
  | nil => exact absurd h hds.1
  | cons d0 ds => exact ⟨d0, ds, rfl, hds.2 d0 (by simp only [litDigits] at h; rw [h]; simp)⟩

theorem identShort_paren (x : Char) : IdentShort ['('] x = true := by
  simp [IdentShort, idStart, Identifier.asciiStart]

/-- **Sign and digits**, followed by any scalar that ends an `INT` token. -/
theorem seg_signed {w : Nat} (b : BitVec w) {c : Char}
    (h : src.chars.toList = pre ++ signedChars b ++ c :: post) (hc : IntStop c) :
    RunSeg src pre.length (pre.length + (signedChars b).length) (if litNeg b then 2 else 1)
      (signedKinds b) := by
  have hds : DecRun (litDigits b).toList := decRun_toString b.toInt.natAbs
  obtain ⟨d0, ds', hdd, hd0⟩ := digits_cons b
  have s2 := fun (q : List Char) (hq : src.chars.toList = q ++ (litDigits b).toList ++ c :: post) =>
    step_int (src := src) (pre := q) (post := post) hds hc hq
  rw [String.ofList_toList] at s2
  have hpos : 0 < (litDigits b).toList.length := by rw [hdd]; simp
  unfold signedChars signedKinds at *
  cases hneg : litNeg b
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h ⊢
    exact RunSeg.tok (s2 pre h) (by omega) (by simp)
  · simp only [hneg, ↓reduceIte] at h ⊢
    have hbs : d0 ≠ '\\' := by rintro rfl; exact absurd hd0 (by decide)
    have s1 := step_fixed (src := src) (pre := pre) (post := ds' ++ c :: post) (s := "-")
      (t := .minus) (c0 := '-') (rest := []) (c := d0) (by decide) (by decide)
      (by rw [h, hdd]; simp) (by decide) (by simpa using hbs) (noLonger_digit hd0)
      (identShort_minus d0)
    have s2 := s2 (pre ++ ['-']) (by rw [h]; simp)
    exact (RunSeg.seq (RunSeg.tok s1 (by simp) (by simp)) (RunSeg.tok s2 (by simp; omega)
      (by simp)) (by simp)).congr rfl (by simp; omega) rfl rfl

/-- `(` before the sign or first digit. -/
theorem seg_lparen_signed {w : Nat} (b : BitVec w) {X : List Char}
    (h : src.chars.toList = pre ++ ['('] ++ signedChars b ++ X) :
    RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  obtain ⟨d0, ds', hdd, hd0⟩ := digits_cons b
  unfold signedChars at h
  cases hneg : litNeg b
  · simp only [hneg, Bool.false_eq_true, ↓reduceIte, List.nil_append, hdd] at h
    have hbs : d0 ≠ '\\' := by rintro rfl; exact absurd hd0 (by decide)
    exact seg_fixed (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := d0)
      (post := ds' ++ X) (by decide) (by decide) (by rw [h]; simp) (by decide)
      (by simpa using hbs) (noLonger_digit hd0) (identShort_paren d0) (by simp)
  · simp only [hneg, ↓reduceIte] at h
    exact seg_fixed (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := '-')
      (post := (litDigits b).toList ++ X) (by decide) (by decide) (by rw [h]; simp) (by decide)
      (by decide) (by decide) (by decide) (by simp)

theorem intStop_of_follow {c : Char} (hc : ExprFollow c) (hd : c ≠ '.') : IntStop c := by
  rcases hc with rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact absurd rfl hd
  · decide

/-- **A constant leaf**, before a `LeafFollow` scalar. -/
theorem seg_leaf : ∀ (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width) {c : Char},
    src.chars.toList = pre ++ leafText t p b ++ c :: post → LeafFollow t p b c →
    ∃ n, RunSeg src pre.length (pre.length + (leafText t p b).length) n (leafKinds t p b)
  | .i32, p, b, c, h, ⟨hc, hdot⟩ => by
    unfold leafText leafKinds at *
    cases hpar : leafParen .i32 p b
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hd : c ≠ '.' := fun e => by have := hdot e; rw [hpar] at this; cases this
      exact ⟨_, seg_signed b h (intStop_of_follow hc hd)⟩
    · simp only [hpar, ↓reduceIte] at h ⊢
      have s1 := seg_lparen_signed (src := src) (pre := pre) b (X := ')' :: c :: post)
        (by rw [h]; simp)
      have s2 := seg_signed (src := src) (pre := pre ++ ['(']) (post := c :: post) b (c := ')')
        (by rw [h]; simp) (by decide)
      have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ signedChars b) (post := post)
        (c := c) (by rw [h]; simp) hc
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
  | .i64, p, b, c, h, ⟨hc, _⟩ => by
    unfold leafText leafKinds at *
    have s1 := seg_lparen_signed (src := src) (pre := pre) b
      (X := " : i64)".toList ++ c :: post) (by rw [h]; simp)
    have s2 := seg_signed (src := src) (pre := pre ++ ['(']) (post := ":".toList ++
      " i64)".toList ++ c :: post) b (c := ' ') (by rw [h]; simp) (by decide)
    have hW : src.chars.toList = (pre ++ ['('] ++ signedChars b) ++ " : i64)".toList ++
        c :: post := by rw [h]; simp
    have t1 := sspaces hW 0 1 (c := ':') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t2 := sfixed hW 1 1 (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have t3 := sspaces hW 2 1 (c := 'i') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t4 := sident hW 3 3 "i64" (c0 := 'i') (rest := ['6', '4']) (c := ')') (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ signedChars b ++ " : i64".toList)
      (post := post) (c := c) (by rw [h]; simp) hc
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2
      (by simp)) t1 (by simp; omega)) t2 (by simp)) t3 (by simp)) t4 (by simp)) s3
      (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩

end Lex

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit
