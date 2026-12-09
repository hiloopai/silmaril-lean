module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFnRoundTrip

@[expose] public section

/-! # Proofs: the `type t_0 = fn() -> i32;` field round-trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg (sfixed sident sspaces snewline sspaces_end)
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip

/-- **The type line, at any offset**: `ManyConst.seg_type` generalized from offset `0`. -/
theorem seg_type_at {src : LexSource} {pre X : List Char}
    (hX : src.chars.toList = pre ++ TL ++ X) :
    RunSeg src pre.length (pre.length + 24) 15 typeKinds := by
  have s := RunSeg.refl (src := src) pre.length
  have s := RunSeg.seq s (sfixed hX 0 4 (s := "type") (t := .type_) (c0 := 't')
    (rest := ['y', 'p', 'e']) (c := ' ') (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 4 1 (c := 't') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 5 3 "t_0" (c0 := 't') (rest := ['_', '0']) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 8 1 (c := '=') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 9 1 (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 10 1 (c := 'f') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 11 2 (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n'])
      (c := '(')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 13 1 (s := "(") (t := .lparen) (c0 := '(') (rest := [])
      (c := ')')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 14 1
      (s := ")") (t := .rparen) (c0 := ')') (rest := []) (c := ' ')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 15 1 (c := '-') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 16 2 (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
    (c := ' ') (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sspaces hX 18 1 (c := 'i') (by decide) (by decide) (by decide) (by decide)
    (by decide)) (by simp)
  have s := RunSeg.seq s (sident hX 19 3 "i32" (c0 := 'i') (rest := ['3', '2']) (c := ';')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (sfixed hX 22 1 (s := ";") (t := .semi) (c0 := ';') (rest := [])
      (c := '\n')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (snewline hX 23 (by decide) (by decide)) (by simp)
  exact s.congr rfl (by simp) (by simp) (by simp [typeKinds])


theorem textSeg_typeI32 : TextSeg typeI32Text typeKinds := by
  intro src pre rest hX
  exact ⟨15, (seg_type_at (src := src) (pre := pre) (X := rest) hX).congr rfl (by rfl) rfl rfl⟩

theorem render_typeI32 : Render.field typeI32Target.desc = .ok typeI32Text := by
  simp only [typeI32Target, Decompile.Convert.L, Located.noLoc, Render.field, Render.subType,
    typeName_zero, Render.funcType, Render.resultType, Render.valType, Decompile.Convert.ident]
  apply congrArg Except.ok
  apply String.ext
  simp [toString, typeI32Text]

theorem fieldCursor_typeI32 : FieldCursor typeKinds 1 typeI32Target := by
  intro ts i k r h
  obtain ⟨lf, hmf, ht⟩ := ManyParse.frun_moduleField_type (k := k) h
  exact ⟨lf, hmf, ManyParse.reloc_type ht⟩

theorem fieldRT_typeI32 : FieldRT typeI32Seg typeI32Text :=
  ⟨render_typeI32, by decide, textSeg_typeI32,
    ⟨⟨.type_, _, rfl, by decide, rfl⟩, by decide, fieldCursor_typeI32⟩⟩

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip in
theorem parseString_render_mixedTy (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, MixedFnRT p ∨ p = (typeI32Seg, typeI32Text)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hm | rfl
  · rcases hm with hm | ⟨i, name, b, rfl⟩
    · rcases hm with hm | ⟨isMut, g, b, hg, rfl⟩
      · rcases hm with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩ |
          ⟨isMut, g, b, hg, rfl⟩
        · exact fieldRT_fnImport m f t hf ht
        · exact fieldRT_globalImport m isMut g T hg
        · exact GlobalRoundTrip.fieldRT_i32Global isMut g b hg
      · exact GlobalI64RoundTrip.fieldRT_i64Global isMut g b hg
    · exact FnRoundTrip.fieldRT_constFn i name b
  · exact fieldRT_typeI32

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip
