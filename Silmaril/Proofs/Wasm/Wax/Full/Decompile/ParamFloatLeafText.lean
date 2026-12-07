module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNum
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Float
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule

@[expose] public section

/-! # Proofs: render and lex a float leaf at every precedence level

* `render_signedFloat`, `render_fleaf`: production `Render.expr n p (floatWax t b)` prints
  `fleafText t p b`.
* `seg_fleaf`: production `lex` reads `fleafText t p b`, before a `FleafFollow` scalar, as exactly
  `fleafKinds t p b`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem render_signedFloat (n p : Nat) (neg : Bool) (s : String)
    (hs : Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NoSignPrefix s) :
    Render.expr n p (signed neg (.float s)) =
      .ok (String.ofList (if neg && decide (12 < p) then '(' :: '-' :: (s.toList ++ [')'])
        else (if neg then ['-'] else []) ++ s.toList)) := by
  obtain ⟨h1, h2, h3⟩ := hs
  cases neg <;>
    simp [signed, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc, Render.expr,
      Render.desc, Render.paren, Render.unOp, Render.pUnary, bind, Except.bind, pure,
      Except.pure, h1, h2, h3]
  split <;> (rw [← String.toList_inj]; simp)

/-- **Render** a float leaf at level `p`. -/
theorem render_fleaf (n p : Nat) : ∀ (t : Silmaril.Wasm.FloatType) (b : BitVec t.width),
    Render.expr n p (floatWax t b) = .ok (String.ofList (fleafText t p b))
  | .f64, b => by
    have h := render_signedFloat n p (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)
      (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.noSignPrefix_floatMag _ _ _)
    exact h
  | .f32, b => by
    have h := render_signedFloat n Render.pAssign (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)
      (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.noSignPrefix_floatMag _ _ _)
    rw [show (floatNeg 8 23 b.toNat && decide (12 < Render.pAssign)) = false by
      simp [Render.pAssign]] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [floatWax, ascribed, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr,
      Render.desc]
    rw [h]
    simp only [Render.valType, bind, Except.bind, pure, Except.pure, fleafText]
    congr 1
    rw [← String.toList_inj]
    simp

theorem exprFollow_of {t : Silmaril.Wasm.FloatType} {p : Nat} {b : BitVec t.width} {c : Char}
    (hc : FleafFollow t p b c) : ExprFollow c := by
  rcases hc with rfl | rfl | rfl | ⟨-, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl rfl))

open Silmaril.Proofs.Wasm.Wax.Full.LexInt in
/-- **Lex** a float leaf at level `p`, before a `FleafFollow` scalar. -/
theorem seg_fleaf {src : LexSource} {pre post : List Char} {c : Char} :
    ∀ (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width),
      src.chars.toList = pre ++ fleafText t p b ++ c :: post → FleafFollow t p b c →
      ∃ n, RunSeg src pre.length (pre.length + (fleafText t p b).length) n (fleafKinds t p b)
  | .f32, p, b, h, hc => by
    have hE := exprFollow_of hc
    have hmag : floatMag 8 23 b.toNat =
        Decompile.Convert.floatMagnitude 8 23 (b.toNat % 2 ^ (8 + 23)) := rfl
    simp only [fleafText, fleafKinds, hmag] at h ⊢
    generalize floatNeg 8 23 b.toNat = neg at h ⊢
    generalize b.toNat % 2 ^ (8 + 23) = bits at h ⊢
    obtain ⟨d, r, hd, hdv⟩ := NumModule.signedMag_head neg 8 23 bits
    have hS : src.chars.toList = pre ++ ['('] ++ d :: (r ++ " : f32)".toList ++ c :: post) := by
      have hd' : ∀ X, (if neg then ['-'] else []) ++
          ((Decompile.Convert.floatMagnitude 8 23 bits).toList ++ X) = d :: (r ++ X) :=
        fun X => by rw [← List.append_assoc, hd]; rfl
      rw [h]; simp only [List.cons_append, List.append_assoc]; rw [hd']
      simp
    have s1 : RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
      have hbs : d ≠ '\\' := by rcases hdv with rfl | rfl | rfl | rfl <;> decide
      exact OpTree.seg_fixed (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := d)
        (by decide) (by decide) hS (by decide) (by simpa using hbs)
        (by rcases hdv with rfl | rfl | rfl | rfl <;> decide) (Lit.identShort_paren d) (by simp)
    have s2 := Float.seg_floatLit neg 8 23 bits (src := src) (pre := pre ++ ['('])
      (post := ":".toList ++ " f32)".toList ++ c :: post) (c := ' ') (by rw [h]; simp)
      (by decide)
    have hW : src.chars.toList = (pre ++ ['('] ++ ((if neg then ['-'] else []) ++
        (Decompile.Convert.floatMagnitude 8 23 bits).toList)) ++ " : f32)".toList ++
        c :: post := by rw [h]; simp
    have t1 := RunSeg.sspaces hW 0 1 (c := ':') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t2 := RunSeg.sfixed hW 1 1 (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have t3 := RunSeg.sspaces hW 2 1 (c := 'f') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t4 := RunSeg.sident hW 3 3 "f32" (c0 := 'f') (rest := ['3', '2']) (c := ')')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := OpTree.seg_rparen (src := src) (pre := pre ++ ['('] ++ ((if neg then ['-'] else [])
      ++ (Decompile.Convert.floatMagnitude 8 23 bits).toList) ++ " : f32".toList) (post := post)
      (c := c) (by rw [h]; simp) hE
    exact ⟨_, (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
      (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq s1 s2 (by simp)) t1 (by simp; omega)) t2
      (by simp)) t3 (by simp)) t4 (by simp)) s3 (by simp; omega)).congr rfl (by simp; omega) rfl
      (by simp [f32LitKinds, floatSignedKinds])⟩
  | .f64, p, b, h, hc => by
    have hmag : floatMag 11 52 b.toNat =
        Decompile.Convert.floatMagnitude 11 52 (b.toNat % 2 ^ (11 + 52)) := rfl
    cases hp : fleafParen .f64 p b with
    | false =>
      have hF : FloatStop c := by
        rcases hc with rfl | rfl | rfl | ⟨hp', rfl⟩
        · decide
        · decide
        · decide
        · rw [hp] at hp'; cases hp'
      simp only [fleafText, fleafKinds, hp, Bool.false_eq_true, ↓reduceIte, hmag] at h ⊢
      generalize floatNeg 11 52 b.toNat = neg at h ⊢
      generalize b.toNat % 2 ^ (11 + 52) = bits at h ⊢
      have s := Float.seg_floatLit neg 11 52 bits (src := src) (pre := pre) h hF
      exact ⟨_, s.congr rfl rfl rfl (by simp [floatSignedKinds])⟩
    | true =>
      have hE := exprFollow_of hc
      simp only [fleafText, fleafKinds, hp, ↓reduceIte, hmag] at h ⊢
      generalize b.toNat % 2 ^ (11 + 52) = bits at h ⊢
      have hS : src.chars.toList = pre ++ ['('] ++ '-' ::
          ((Decompile.Convert.floatMagnitude 11 52 bits).toList ++ ')' :: c :: post) := by
        rw [h]; simp
      have s1 : RunSeg src pre.length (pre.length + 1) 1 [.lparen] :=
        OpTree.seg_fixed (s := "(") (t := .lparen) (c0 := '(') (rest := []) (c := '-')
          (by decide) (by decide) hS (by decide) (by decide) (by decide)
          (Lit.identShort_paren '-') (by simp)
      have s2 := Float.seg_floatLit true 11 52 bits (src := src) (pre := pre ++ ['('])
        (post := c :: post) (c := ')') (by rw [h]; simp) (by decide)
      have s3 := OpTree.seg_rparen (src := src) (pre := pre ++ ['('] ++ ('-' ::
        (Decompile.Convert.floatMagnitude 11 52 bits).toList)) (post := post) (c := c)
        (by rw [h]; simp) hE
      exact ⟨_, (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq
        (Silmaril.Wasm.Wax.Full.LexInt.RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr
        rfl (by simp; omega) rfl (by simp [floatSignedKinds])⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafText
