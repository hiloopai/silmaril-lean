module

public import Silmaril.Wasm.Wax.Full.LexInt.LetRet.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun

@[expose] public section

/-! # Proofs: the `let` / `return` statements lex as `StmtLex` statements -/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg (sfixed sident sspaces sspaces_end)

theorem localName_two : Decompile.Convert.localName 2 = "x_2" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 2 < 10 by decide),
    (Nat.digitChar_eq_two.2 rfl : Nat.digitChar 2 = '2')]
  rfl

section
variable {src : LexSource} {pre X X' : List Char} {x0 : Char}

theorem seg_letPre (t : Silmaril.Wasm.IntType) (hX : src.chars.toList = pre ++ letPre t ++ X)
    (hXc : X = x0 :: X') (h1 : x0 ≠ ' ') (h2 : x0 ≠ '\t') :
    RunSeg src pre.length (pre.length + 15) 9
      [.let_, .ident "x_2", .colon, .ident (tyName t), .equal] := by
  cases t
  · -- i32
    have s := RunSeg.refl (src := src) (pre.length + 0)
    have s := RunSeg.seq s (sfixed hX 0 3 (s := "let") (t := .let_) (c0 := 'l')
      (rest := ['e', 't']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces hX 3 1 (c := 'x') (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sident hX 4 3 "x_2" (c0 := 'x') (rest := ['_', '2'])
      (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sfixed hX 7 1 (s := ":") (t := .colon) (c0 := ':')
      (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces hX 8 1 (c := 'i') (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sident hX 9 3 "i32" (c0 := 'i') (rest := ['3', '2'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces hX 12 1 (c := '=') (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sfixed hX 13 1 (s := "=") (t := .equal) (c0 := '=')
      (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces_end hX 14 1 hXc (by decide) (by decide) (by decide) h1 h2)
      (by simp)
    exact s.congr (by simp) (by simp) (by simp) (by simp [tyName])
  · -- i64
    have s := RunSeg.refl (src := src) (pre.length + 0)
    have s := RunSeg.seq s (sfixed hX 0 3 (s := "let") (t := .let_) (c0 := 'l')
      (rest := ['e', 't']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces hX 3 1 (c := 'x') (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sident hX 4 3 "x_2" (c0 := 'x') (rest := ['_', '2'])
      (c := ':') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sfixed hX 7 1 (s := ":") (t := .colon) (c0 := ':')
      (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces hX 8 1 (c := 'i') (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sident hX 9 3 "i64" (c0 := 'i') (rest := ['6', '4'])
      (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces hX 12 1 (c := '=') (by decide) (by decide) (by decide)
      (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sfixed hX 13 1 (s := "=") (t := .equal) (c0 := '=')
      (rest := []) (c := ' ') (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
    have s := RunSeg.seq s (sspaces_end hX 14 1 hXc (by decide) (by decide) (by decide) h1 h2)
      (by simp)
    exact s.congr (by simp) (by simp) (by simp) (by simp [tyName])
theorem seg_ret {post : List Char}
    (hX : src.chars.toList = pre ++ "return x_2".toList ++ ';' :: post) :
    RunSeg src pre.length (pre.length + 10) 3 [.return_, .ident "x_2"] := by
  have hX' : src.chars.toList = pre ++ "return x_2;".toList ++ post := by rw [hX]; simp
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (sfixed hX' 0 6 (s := "return") (t := .return_) (c0 := 'r')
    (rest := ['e', 't', 'u', 'r', 'n']) (c := ' ') (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX' 6 1 (c := 'x') (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg.sident hX' 7 3 "x_2"
    (c0 := 'x') (rest := ['_', '2']) (c := ';') (by simp) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)
end

theorem stmtLex_let (t : Silmaril.Wasm.IntType) (e : OpTree) : StmtLex (letStmt t e) := by
  refine ⟨?_, ?_, ?_⟩
  · cases t <;> exact ⟨'l', _, rfl, by decide, by decide⟩
  · intro c hc
    simp only [letStmt, List.mem_append] at hc
    rcases hc with hc | hc
    · have : (letPre t).all (fun c => decide (c.toNat < 128)) = true := by cases t <;> decide
      simpa using List.all_eq_true.mp this c hc
    · simpa using List.all_eq_true.mp
        (Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.opText_ascii 0 e) c hc
  · intro src pre post h
    obtain ⟨d, r, hd, hdv⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.opText_head e 0
    have hne := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.head_ne hdv
    have s1 := seg_letPre (src := src) (pre := pre) t (X := opText 0 e ++ ';' :: post) (x0 := d)
      (X' := r ++ ';' :: post) (by rw [h]; simp [letStmt]) (by rw [hd]; simp) hne.1 hne.2
    obtain ⟨n2, s2⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e 0 (src := src)
      (pre := pre ++ letPre t) (post := post) (c := ';') (by rw [h]; simp [letStmt])
      (.inr (.inr (.inr rfl)))
    have hl : (letPre t).length = 15 := by cases t <;> rfl
    refine ⟨_, (RunSeg.seq s1 s2 (by simp [hl])).congr rfl ?_ rfl ?_⟩
    · simp [letStmt, hl]; omega
    · simp [letStmt, localName_two]

theorem stmtLex_ret : StmtLex retStmt := by
  refine ⟨⟨'r', _, rfl, by decide, by decide⟩, ?_, ?_⟩
  · intro c hc
    have ha : "return x_2".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
    simpa using List.all_eq_true.mp ha c hc
  · intro src pre post h
    exact ⟨3, (seg_ret (src := src) (pre := pre) h).congr rfl (by simp [retStmt]) rfl
      (by simp [retStmt, localName_two])⟩

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet
