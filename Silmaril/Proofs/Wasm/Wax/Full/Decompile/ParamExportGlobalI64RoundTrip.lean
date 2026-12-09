module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalI64RoundTrip

@[expose] public section

/-! # Proofs: exported `i64` constant globals round-trip -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

theorem textSeg_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    TextSeg (exportI64GlobalText name isMut g b)
      (exportGlobalToks name isMut g .i64 (leafKinds .i64 2 b)) := by
  intro src pre X hX
  have hT : (exportI64GlobalText name isMut g b).toList =
      (exportText name).toList ++ (i64GlobalText isMut g b).toList := by
    simp [exportI64GlobalText, String.toList_append]
  rw [hT] at hX
  obtain ⟨n1, s1⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.seg_exportLine
    (src := src) name (pre := pre) (X := (i64GlobalText isMut g b).toList ++ X) (by rw [hX]; simp)
  obtain ⟨n2, s2⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.textSeg_i64Global
    isMut g b hg src (pre ++ (exportText name).toList) X (by rw [hX]; simp)
  have hEL : (exportText name).toList.length = (exportText name).length := String.length_toList
  simp only [List.length_append, hEL] at s2
  refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl (by simp [exportGlobalToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append] at e2
  omega

theorem render_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64) :
    Render.field (exportI64GlobalSeg name isMut g b).target.desc =
      .ok (exportI64GlobalText name isMut g b) := by
  have hl : Render.expr 0 Render.pAssign (litWax .i64 b) =
      .ok (String.ofList (leafText .i64 2 b)) := render_litWax 0 Render.pAssign .i64 b
  have ha : Render.attr (Decompile.Convert.stringAttr "export" name) =
      .ok ("#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]") := by
    simp [Render.attr, Decompile.Convert.stringAttr, Decompile.Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.expr, Render.desc, toString]
    rfl
  cases isMut <;>
  · simp only [exportI64GlobalSeg, exportGlobalSeg, exportGlobalTarget, Render.field,
      Render.attributes, List.mapM_cons, List.mapM_nil, ha, Render.valType, SType.full, hl,
      exportI64GlobalText, exportText, i64GlobalText, FieldRoundTrip.mutText]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append, toString]

theorem ascii_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    ∀ c ∈ (exportI64GlobalText name isMut g b).toList, c.toNat < 128 :=
  asc_append (asc_append (asc_append (by decide) (StringLit.stringLit_ascii _)) (by decide))
    (Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.ascii_i64Global isMut g b hg)

theorem exportI64GlobalSeg_ok (name : String) (isMut : Bool) (g : String) (b : BitVec 64) :
    (exportI64GlobalSeg name isMut g b).Ok :=
  exportGlobalSeg_ok (Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.exprCursor_i64Lit b)
    (by simp [leafKinds]; omega)

theorem fieldRT_exportI64Global (name : String) (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    FieldRT (exportI64GlobalSeg name isMut g b) (exportI64GlobalText name isMut g b) :=
  ⟨render_exportI64Global name isMut g b, ascii_exportI64Global name isMut g b hg,
    textSeg_exportI64Global name isMut g b hg, exportI64GlobalSeg_ok name isMut g b⟩

theorem parseString_render_mixedExp64 (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ name isMut g b, IdentOk g ':' = true ∧
        p = (exportI64GlobalSeg name isMut g b, exportI64GlobalText name isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine FieldRoundTrip.parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hrt | ⟨name, isMut, g, b, hg, rfl⟩
  · exact hrt
  · exact fieldRT_exportI64Global name isMut g b hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalI64RoundTrip
