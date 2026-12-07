module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDEncode
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Pipeline.Thms

@[expose] public section

/-! # Proofs: encoder success on the `f32` constant module, and its bytes composition -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

/-- The function's code entry encodes. -/
theorem encCode_ok (b : BitVec 32) :
    ∃ cb, encCode (Func.mk ⟨⟨0, by decide⟩⟩ [] [.floatConst .f32 b]) = .ok cb ∧ cb.length ≤ 18 := by
  obtain ⟨e, he, le⟩ := encExpr_xtree_bound (.flt .f32 b) rfl
  have hle : e.length ≤ 12 := by simp [xBound, fConstBound] at le; omega
  have hl : encLocals [] = .ok (encU 0 ++ []) := rfl
  have h0 : (encU 0).length = 1 := by rw [encU]; simp
  have hn : (encU 0 ++ [] ++ e).length < 2 ^ 32 := by
    simp only [List.length_append, h0, List.length_nil]; omega
  refine ⟨encU (encU 0 ++ [] ++ e).length ++ (encU 0 ++ [] ++ e), ?_, ?_⟩
  · unfold encCode
    split
    · simp only [hl, show [Instr.floatConst .f32 b] = (XTree.flt .f32 b).code from rfl, he, ok_bind,
        DEncode.encU32_ok hn]
      rfl
    · rename_i hc; exact absurd (by simp) hc
  · have := DEncode.encU_length_le_five hn
    simp only [List.length_append, h0, List.length_nil] at this ⊢
    omega

/-- **Production encoder success** on the exported `f32` constant module. -/
theorem encodeModule_ok (b : BitVec 32) :
    ∃ bs, encodeModule? (constModule (.num (.float .f32)) (.floatConst .f32 b)) = .ok bs := by
  obtain ⟨cb, hcb, lcb⟩ := encCode_ok b
  have hco : encVec encCode (constModule (.num (.float .f32)) (.floatConst .f32 b)).funcs =
      .ok (encU 1 ++ cb) := by
    obtain ⟨bs, hl, hv, -, -⟩ := encVec_ok_le encCode (fun _ => 18)
      (constModule (.num (.float .f32)) (.floatConst .f32 b)).funcs (by simp [constModule])
      (fun f hf => by
        simp only [constModule, List.mem_singleton] at hf; subst hf; exact ⟨cb, hcb, lcb⟩)
    have : bs = cb := by
      simp only [constModule, encList, hcb] at hl
      simpa [bind, Except.bind, pure, Except.pure] using hl.symm
    subst this; exact hv
  have h0 : (encU 1).length = 1 := by rw [encU]; simp
  obtain ⟨s10, g10⟩ := encSection_ok_of_lt (n := 10)
    (c := (constModule (.num (.float .f32)) (.floatConst .f32 b)).funcs.length)
    (body := encU 1 ++ cb) (by simp only [List.length_append, h0]; omega)
  have hadm : ((true && !(constModule (.num (.float .f32)) (.floatConst .f32 b)).data.isEmpty) ||
      (Binary.Core.codesDataIdxs ((constModule (.num (.float .f32)) (.floatConst .f32 b)).funcs.map
        fun f => (f.locals, f.body))).isEmpty) = true := by
    simp [constModule, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
      Binary.Core.Instr.dataIdxs]
  unfold encodeModule? encodeModuleWith?
  rw [ite_eq_left hadm]
  generalize hM : constModule (.num (.float .f32)) (.floatConst .f32 b) = M at hco g10
  have hty : ∃ x, encVec encRecType M.types = .ok x := by subst hM; exact ⟨_, rfl⟩
  have hfn : ∃ x, encVec (fun f : Func => pure (encIdx f.type)) M.funcs = .ok x := by
    subst hM; exact ⟨_, rfl⟩
  have hex : ∃ x, encVec encExport M.exports = .ok x := by subst hM; exact ⟨_, rfl⟩
  obtain ⟨ty, hty⟩ := hty
  obtain ⟨fn, hfn⟩ := hfn
  obtain ⟨ex, hex⟩ := hex
  have hs1 : ∃ x, encSection 1 M.types.length ty = .ok x := by
    subst hM; apply encSection_ok_of_lt
    simp only [encVec] at hty; cases hty
    dsimp only [constModule, List.length_cons, List.length_nil]; decide +kernel
  have hs3 : ∃ x, encSection 3 M.funcs.length fn = .ok x := by
    subst hM; apply encSection_ok_of_lt; cases hfn
    rw [show Func.type (Func.mk ⟨⟨0, by decide⟩⟩ [] [Instr.floatConst .f32 b]) = ⟨⟨0, by decide⟩⟩
      from rfl]
    dsimp only [constModule, List.length_cons, List.length_nil]; decide +kernel
  have hs7 : ∃ x, encSection 7 M.exports.length ex = .ok x := by
    subst hM; apply encSection_ok_of_lt; cases hex
    dsimp only [constModule, List.length_cons, List.length_nil]; decide +kernel
  obtain ⟨s1, g1⟩ := hs1
  obtain ⟨s3, g3⟩ := hs3
  obtain ⟨s7, g7⟩ := hs7
  have him : encVec encImport M.imports = .ok (encU 0 ++ []) := by subst hM; rfl
  have hme : encVec encMemory M.memories = .ok (encU 0 ++ []) := by subst hM; rfl
  have htg : encVec (fun t : TagType => pure (encTagType t)) M.tags = .ok (encU 0 ++ []) := by
    subst hM; rfl
  have hgl : encVec encGlobal M.globals = .ok (encU 0 ++ []) := by subst hM; rfl
  have hda : encVec encData M.data = .ok (encU 0 ++ []) := by subst hM; rfl
  have hdc : encU32 M.data.length = .ok (encU 0) := by subst hM; rfl
  have htb : encVec (encTableWith encExpr) M.tables = .ok (encU 0 ++ []) := by subst hM; rfl
  have hel : encVec encElem M.elems = .ok (encU 0 ++ []) := by subst hM; rfl
  have g2 : encSection 2 M.imports.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  have g4 : encSection 4 M.tables.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  have g5 : encSection 5 M.memories.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  have g13 : encSection 13 M.tags.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  have g6 : encSection 6 M.globals.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  have g8 : encSection 8 (if M.start.isSome then 1 else 0) (encStart M.start) = .ok [] := by
    subst hM; rfl
  have g9 : encSection 9 M.elems.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  have g12 : encSection 12 (if (true && !M.data.isEmpty) = true then 1 else 0) (encU 0) =
      .ok [] := by subst hM; rfl
  have g11 : encSection 11 M.data.length (encU 0 ++ []) = .ok [] := by subst hM; rfl
  simp only [hty, him, hfn, hme, htg, hgl, hex, hco, hda, hdc, htb, hel, ok_bind,
    g1, g2, g3, g4, g5, g13, g6, g7, g8, g9, g12, g10, g11]
  exact ⟨_, rfl⟩

theorem withinLocalsLimit (b : BitVec 32) :
    Binary.Core.WithinLocalsLimit (constModule (.num (.float .f32)) (.floatConst .f32 b)) := by
  intro f hf
  simp only [constModule, List.mem_singleton] at hf
  subst hf
  change 0 ≤ Binary.Core.Decode.maxLocals
  decide

theorem decode_constF32_of_encoded (b : BitVec 32) {bs : List UInt8}
    (henc : encodeModule? (constF32 b) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = some (constF32 b) :=
  Binary.Core.decode?_encodeModule? henc (withinLocalsLimit b)

/-- Render, then parse, of the decompiled `f32` module, landing exactly on the located template. -/
theorem render_parse_located (b : BitVec 32) :
    ∃ s ls lc, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF32 b
  have hr' : relocModule Loc.dummy p = constF32AstAt b .dummy Loc.dummy := by
    rw [F32ModuleLower.constF32AstAt_dummy]; exact hrel
  obtain ⟨ls, lc, rfl⟩ := F32Pipeline.constF32AstAt_of_reloc b hr'
  exact ⟨s, ls, lc, hr, hp⟩

theorem constF32_decoded_source_compile (b : BitVec 32) {bytes : ByteArray}
    (hd : Binary.Core.Decode.decodeModule bytes = .ok (constF32 b)) :
    ∃ s ls lc, Convert.decompileBytes bytes = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) ∧
      RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) := by
  obtain ⟨s, ls, lc, hr, hp⟩ := render_parse_located b
  exact ⟨s, ls, lc, decompileBytes_of_decode_decompile hd (decompile_constF32 b), hr, hp,
    F32ModuleLower.compileCore_constF32AstAt b ls lc⟩

theorem constF32_bytes_source_compile (b : BitVec 32) :
    ∃ bs s ls lc, encodeModule? (constF32 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok (constF32AstAt b ls lc) ∧
      RoundTrip.compileCore (constF32AstAt b ls lc) = .ok (constF32 b) ∧
      (RoundTrip.compileCore (constF32AstAt b ls lc) >>= encodeModule?) = .ok bs := by
  obtain ⟨bs, henc⟩ := encodeModule_ok b
  obtain ⟨s, ls, lc, hr, hp⟩ := render_parse_located b
  have hc := F32ModuleLower.compileCore_constF32AstAt b ls lc
  refine ⟨bs, s, ls, lc, henc,
    decompileBytes_of_encoded_decompile (decompile_constF32 b) (withinLocalsLimit b) henc,
    hr, hp, hc, ?_⟩
  rw [hc]
  exact henc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32BytesSource
