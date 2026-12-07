module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeParamsRoundTrip

@[expose] public section

/-! # Proofs: exported `i32` constant globals round-trip -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-- **The attribute line** `#[export = "name"]` and its newline, followed by anything. -/
theorem seg_exportLine {src : LexSource} (name : String) {pre X : List Char}
    (h : src.chars.toList = pre ++ (exportText name).toList ++ X) :
    ∃ n, RunSeg src pre.length (pre.length + (exportText name).length) n (exportToks name) := by
  have hS := StringLit.stringLit_toList name.toUTF8.toList
  generalize hSdef : Render.stringLit name.toUTF8.toList = S at hS h ⊢
  generalize hB : StringLit.body name.toUTF8.toList = B at hS
  have hT : (exportText name).toList =
      ['#', '[', 'e', 'x', 'p', 'o', 'r', 't', ' ', '=', ' '] ++ S.toList ++ [']', '\n'] := by
    unfold exportText; rw [hSdef]; simp [String.toList_append]
  rw [hT] at h
  have e : src.chars.toList = pre ++ ['#'] ++ '[' :: ('e' :: 'x' :: 'p' :: 'o' :: 'r' :: 't' ::
      ' ' :: '=' :: ' ' :: (S.toList ++ ']' :: '\n' :: X)) := by rw [h]; simp
  have s1 := seg_fixed (src := src) (s := "#") (t := .sharp) (c0 := '#') (rest := []) (c := '[')
    (pre := pre) rfl (by decide) e (by decide) (by decide) (by decide) (by decide) (by simp)
  have s2 := seg_fixed (src := src) (s := "[") (t := .lbracket) (c0 := '[') (rest := []) (c := 'e')
    (pre := pre ++ ['#']) (post := 'x' :: 'p' :: 'o' :: 'r' :: 't' :: ' ' :: '=' :: ' ' ::
      (S.toList ++ ']' :: '\n' :: X)) rfl (by decide) (by rw [e]; simp) (by decide) (by decide)
    (by decide) (by decide) (by simp)
  have s3 := seg_ident (src := src) (w := "export") (c := ' ') (pre := pre ++ ['#', '['])
    (post := '=' :: ' ' :: (S.toList ++ ']' :: '\n' :: X)) (by decide) (by rw [e]; simp)
  have s4 := seg_space (src := src) (pre := pre ++ ['#', '[', 'e', 'x', 'p', 'o', 'r', 't'])
    (d := '=') (post := ' ' :: (S.toList ++ ']' :: '\n' :: X)) (by rw [e]; simp) (by decide)
    (by decide)
  have s5 := seg_fixed (src := src) (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (pre := pre ++ ['#', '[', 'e', 'x', 'p', 'o', 'r', 't', ' ']) (post := S.toList ++ ']' :: '\n' :: X)
    rfl (by decide) (by rw [e]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
  have s6 := seg_space (src := src) (pre := pre ++ ['#', '[', 'e', 'x', 'p', 'o', 'r', 't', ' ', '='])
    (d := '"') (post := B ++ '"' :: ']' :: '\n' :: X) (by rw [e, hS]; simp) (by decide) (by decide)
  have s7 := RunSeg.tok (StringLit.step_stringLit (src := src)
    (pre := pre ++ ['#', '[', 'e', 'x', 'p', 'o', 'r', 't', ' ', '=', ' ']) (post := ']' :: '\n' :: X)
    name.toUTF8.toList (by rw [e, hSdef]; simp))
    (by
      have h1 : S.toList.length = S.length := String.length_toList
      have h2 := congrArg List.length hS
      simp at h2
      simp only [hSdef, ← String.length_toList] at *
      omega) (by simp)
  rw [hSdef] at s7
  have s8 := seg_fixed (src := src) (s := "]") (t := .rbracket) (c0 := ']') (rest := []) (c := '\n')
    (pre := pre ++ ['#', '[', 'e', 'x', 'p', 'o', 'r', 't', ' ', '=', ' '] ++ S.toList) (post := X)
    rfl (by decide) (by rw [e]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
  have s9 := RunSeg.skip (step_newline (src := src)
    (pre := pre ++ ['#', '[', 'e', 'x', 'p', 'o', 'r', 't', ' ', '=', ' '] ++ S.toList ++ [']'])
    (post := X) (by rw [e]; simp)) (by omega)
  have hSL : S.toList.length = S.length := String.length_toList
  simp only [List.length_append, List.length_cons, List.length_nil, hSL] at s1 s2 s3 s4 s5 s6 s7 s8 s9
  have h6 : "export".length = 6 := rfl
  simp only [h6] at s3
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega)) s6 (by omega))
    s7 (by omega)) s8 (by omega)) s9 (by omega)).congr rfl ?_ rfl (by simp [exportToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at e2
  omega

theorem textSeg_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    TextSeg (exportI32GlobalText name isMut g b)
      (exportGlobalToks name isMut g .i32 (signedKinds b)) := by
  intro src pre X hX
  have hT : (exportI32GlobalText name isMut g b).toList =
      (exportText name).toList ++ (i32GlobalText isMut g b).toList := by
    simp [exportI32GlobalText, String.toList_append]
  rw [hT] at hX
  obtain ⟨n1, s1⟩ := seg_exportLine (src := src) name (pre := pre)
    (X := (i32GlobalText isMut g b).toList ++ X) (by rw [hX]; simp)
  obtain ⟨n2, s2⟩ := GlobalRoundTrip.textSeg_i32Global isMut g b hg src
    (pre ++ (exportText name).toList) X (by rw [hX]; simp)
  have hEL : (exportText name).toList.length = (exportText name).length := String.length_toList
  simp only [List.length_append, hEL] at s2
  refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl (by simp [exportGlobalToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append] at e2
  omega

theorem render_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32) :
    Render.field (exportI32GlobalSeg name isMut g b).target.desc =
      .ok (exportI32GlobalText name isMut g b) := by
  have hl : Render.expr 0 Render.pAssign (litWax .i32 b) = .ok (String.ofList (signedChars b)) := by
    have h0 := render_litWax 0 Render.pAssign .i32 b
    have hp : leafText .i32 Render.pAssign b = signedChars b := by
      simp [leafText, leafParen, Render.pAssign]; rfl
    rw [hp] at h0
    exact h0
  have ha : Render.attr (Decompile.Convert.stringAttr "export" name) =
      .ok ("#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]") := by
    simp [Render.attr, Decompile.Convert.stringAttr, Decompile.Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.expr, Render.desc, toString]
    rfl
  cases isMut <;>
  · simp only [exportI32GlobalSeg, exportGlobalSeg, exportGlobalTarget, Render.field,
      Render.attributes, List.mapM_cons, List.mapM_nil, ha, Render.valType, SType.full, hl,
      exportI32GlobalText, exportText, i32GlobalText, FieldRoundTrip.mutText]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append, toString]

theorem ascii_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    ∀ c ∈ (exportI32GlobalText name isMut g b).toList, c.toNat < 128 :=
  asc_append (asc_append (asc_append (by decide) (StringLit.stringLit_ascii _)) (by decide))
    (Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.ascii_i32Global isMut g b hg)

theorem exportI32GlobalSeg_ok (name : String) (isMut : Bool) (g : String) (b : BitVec 32) :
    (exportI32GlobalSeg name isMut g b).Ok :=
  exportGlobalSeg_ok (GlobalRoundTrip.exprCursor_i32Lit b) (by
    by_cases hn : b.toInt < 0 <;> simp [signedKinds, litNeg, hn])

theorem fieldRT_exportI32Global (name : String) (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    FieldRT (exportI32GlobalSeg name isMut g b) (exportI32GlobalText name isMut g b) :=
  ⟨render_exportI32Global name isMut g b, ascii_exportI32Global name isMut g b hg,
    textSeg_exportI32Global name isMut g b hg, exportI32GlobalSeg_ok name isMut g b⟩

theorem parseString_render_mixedExp (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ name isMut g b, IdentOk g ':' = true ∧
        p = (exportI32GlobalSeg name isMut g b, exportI32GlobalText name isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine FieldRoundTrip.parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hrt | ⟨name, isMut, g, b, hg, rfl⟩
  · exact hrt
  · exact fieldRT_exportI32Global name isMut g b hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
