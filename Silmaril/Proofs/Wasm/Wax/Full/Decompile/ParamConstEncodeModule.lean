module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstFixedSectionsThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeThms
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncodeModule

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constI32_encodeModule_eq (b : BitVec 32) :
    ∃ body, encExpr [.intConst .i32 b] = .ok body ∧
      encodeModule? (constI32 b) =
        .ok (header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++
          [3, 2, 1, 0] ++ [7, 7, 1, 3, 114, 117, 110, 0, 0] ++
          ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++
            ([0] ++ body)).length ++
            (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)))) := by
  obtain ⟨body, hbody, hcodes, hsection⟩ := constI32_codes_section_eq b
  obtain ⟨hty, gty, hfn, gfn, hex, gex⟩ := constI32_fixed_sections b
  obtain ⟨him, hme, htg, hgl, htb, hel, hda, hdc⟩ :=
    constI32_empty_encoder_inputs b
  have g2 : encSection 2 (constI32 b).imports.length [0] = .ok [] := by
    change encSection 2 0 [0] = .ok []
    exact encSection_zero
  have g4 : encSection 4 (constI32 b).tables.length [0] = .ok [] := by
    change encSection 4 0 [0] = .ok []
    exact encSection_zero
  have g5 : encSection 5 (constI32 b).memories.length [0] = .ok [] := by
    change encSection 5 0 [0] = .ok []
    exact encSection_zero
  have g13 : encSection 13 (constI32 b).tags.length [0] = .ok [] := by
    change encSection 13 0 [0] = .ok []
    exact encSection_zero
  have g6 : encSection 6 (constI32 b).globals.length [0] = .ok [] := by
    change encSection 6 0 [0] = .ok []
    exact encSection_zero
  have g8 : encSection 8 0 [] = .ok [] := encSection_zero
  have g9 : encSection 9 (constI32 b).elems.length [0] = .ok [] := by
    change encSection 9 0 [0] = .ok []
    exact encSection_zero
  have g12 : encSection 12 0 [0] = .ok [] := encSection_zero
  have g11 : encSection 11 (constI32 b).data.length [0] = .ok [] := by
    change encSection 11 0 [0] = .ok []
    exact encSection_zero
  refine ⟨body, hbody, ?_⟩
  have hdata : (constI32 b).data = [] := rfl
  have hfuncs : (constI32 b).funcs =
      [Func.mk ⟨⟨0, by decide⟩⟩ []
        [.intConst .i32 (b : BitVec IntType.i32.width)]] := rfl
  rw [hfuncs] at hfn hcodes
  rw [hdata] at hda hdc g11
  simp only [List.length_nil] at hdc g11
  have htypes_len : (constI32 b).types.length = 1 := by rfl
  have himports_len : (constI32 b).imports.length = 0 := by rfl
  have hfuncs_len : (constI32 b).funcs.length = 1 := by rfl
  have htables_len : (constI32 b).tables.length = 0 := by rfl
  have hmemories_len : (constI32 b).memories.length = 0 := by rfl
  have htags_len : (constI32 b).tags.length = 0 := by rfl
  have hglobals_len : (constI32 b).globals.length = 0 := by rfl
  have hexports_len : (constI32 b).exports.length = 1 := by rfl
  have helems_len : (constI32 b).elems.length = 0 := by rfl
  have hstart_none : (constI32 b).start = none := by rfl
  unfold encodeModule? encodeModuleWith?
  rw [hdata, hfuncs]
  simp only [htypes_len, himports_len, hfuncs_len, htables_len, hmemories_len,
    htags_len, hglobals_len, hexports_len, helems_len, hstart_none,
    List.length_cons, List.length_nil, List.isEmpty_nil,
    Bool.not_false, Bool.true_and, Bool.or_true, Option.isSome_none,
    Bool.false_eq_true, IntType.width, ↓reduceIte]
  rw [if_pos (by simp [codesDataIdxs, Expr.dataIdxs, Instr.dataIdxs])]
  simp only [bind, Except.bind, pure, Except.pure]
  simp only [hty, him, hfn, hme, htg, hgl,
    hex, hcodes, hda, hdc, htb, hel, gty, g2, gfn, g4, g5, g13, g6, gex,
    g8, g9, g12, hsection, g11]
  simp only [List.append_assoc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstEncodeModule
