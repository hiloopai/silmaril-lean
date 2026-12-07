module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDEncode
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

/-! # Proofs: encoder success on the integer-constant module, and the `i64` bytes composition

* `encCode_ok`: the code entry. The expression bytes come from the XTree encoder's public
  `encExpr_xtree_bound (.int t b)`, so no new LEB128 argument is made. The locals vector is empty,
  and the size prefix fits.
* `encodeModule_ok`: production `encodeModule?`, section by section, following #9241's
  `KTreesEncode.encodeModule_ok`. The code section uses `encVec_ok_le` and `encSection_ok_of_lt`
  (`XTreeModuleEncode`). The type, function and export sections are concrete, and their lengths are
  closed by kernel evaluation. The remaining sections are empty.
* `withinLocalsLimit`, `decode_constI64_of_encoded`: the generic `decode?_encodeModule?`.
* `constI64_bytes_source_compile`: the generic `decompileBytes_of_encoded_decompile` with
  `decompile_constI64`, then `render_constI64`, `parseString_render_constI64_located`, and
  #9248's `compileCore_constI64AstAt`. The re-encode equality follows by rewriting with that
  compile-back.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntEncode

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

/-- The function's code entry encodes. -/
theorem encCode_ok (t : IntType) (b : BitVec t.width) :
    ∃ cb, encCode (Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst t b]) = .ok cb ∧ cb.length ≤ 18 := by
  obtain ⟨e, he, le⟩ := encExpr_xtree_bound (.int t b) rfl
  have hle : e.length ≤ 12 := by cases t <;> simp [xBound, sConstBound] at le <;> omega
  have hl : encLocals [] = .ok (encU 0 ++ []) := rfl
  have h0 : (encU 0).length = 1 := by rw [encU]; simp
  have hn : (encU 0 ++ [] ++ e).length < 2 ^ 32 := by
    simp only [List.length_append, h0, List.length_nil]; omega
  refine ⟨encU (encU 0 ++ [] ++ e).length ++ (encU 0 ++ [] ++ e), ?_, ?_⟩
  · unfold encCode
    split
    · simp only [hl, show [Instr.intConst t b] = (XTree.int t b).code from rfl, he, ok_bind,
        DEncode.encU32_ok hn]
      rfl
    · rename_i hc; exact absurd (by simp) hc
  · have := DEncode.encU_length_le_five hn
    simp only [List.length_append, h0, List.length_nil] at this ⊢
    omega

/-- **Production encoder success** on the exported integer-constant module, both widths. -/
theorem encodeModule_ok (t : IntType) (b : BitVec t.width) :
    ∃ bs, encodeModule? (constModule (.num (.int t)) (.intConst t b)) = .ok bs := by
  obtain ⟨cb, hcb, lcb⟩ := encCode_ok t b
  have hco : encVec encCode (constModule (.num (.int t)) (.intConst t b)).funcs =
      .ok (encU 1 ++ cb) := by
    obtain ⟨bs, hl, hv, -, -⟩ := encVec_ok_le encCode (fun _ => 18)
      (constModule (.num (.int t)) (.intConst t b)).funcs (by simp [constModule])
      (fun f hf => by
        simp only [constModule, List.mem_singleton] at hf; subst hf; exact ⟨cb, hcb, lcb⟩)
    have : bs = cb := by
      simp only [constModule, encList, hcb] at hl
      simpa [bind, Except.bind, pure, Except.pure] using hl.symm
    subst this; exact hv
  have h0 : (encU 1).length = 1 := by rw [encU]; simp
  obtain ⟨s10, g10⟩ := encSection_ok_of_lt (n := 10)
    (c := (constModule (.num (.int t)) (.intConst t b)).funcs.length)
    (body := encU 1 ++ cb) (by simp only [List.length_append, h0]; omega)
  have hadm : ((true && !(constModule (.num (.int t)) (.intConst t b)).data.isEmpty) ||
      (Binary.Core.codesDataIdxs ((constModule (.num (.int t)) (.intConst t b)).funcs.map
        fun f => (f.locals, f.body))).isEmpty) = true := by
    simp [constModule, Binary.Core.codesDataIdxs, Binary.Core.Expr.dataIdxs,
      Binary.Core.Instr.dataIdxs]
  unfold encodeModule? encodeModuleWith?
  rw [ite_eq_left hadm]
  generalize hM : constModule (.num (.int t)) (.intConst t b) = M at hco g10
  have hty : ∃ x, encVec encRecType M.types = .ok x := by subst hM; cases t <;> exact ⟨_, rfl⟩
  have hfn : ∃ x, encVec (fun f : Func => pure (encIdx f.type)) M.funcs = .ok x := by
    subst hM; exact ⟨_, rfl⟩
  have hex : ∃ x, encVec encExport M.exports = .ok x := by subst hM; exact ⟨_, rfl⟩
  obtain ⟨ty, hty⟩ := hty
  obtain ⟨fn, hfn⟩ := hfn
  obtain ⟨ex, hex⟩ := hex
  have hs1 : ∃ x, encSection 1 M.types.length ty = .ok x := by
    subst hM; apply encSection_ok_of_lt
    cases t
    all_goals
      simp only [encVec] at hty; cases hty
      dsimp only [constModule, List.length_cons, List.length_nil]; decide +kernel
  have hs3 : ∃ x, encSection 3 M.funcs.length fn = .ok x := by
    subst hM; apply encSection_ok_of_lt; cases hfn
    rw [show Func.type (Func.mk ⟨⟨0, by decide⟩⟩ [] [Instr.intConst t b]) = ⟨⟨0, by decide⟩⟩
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

theorem withinLocalsLimit (t : IntType) (b : BitVec t.width) :
    Binary.Core.WithinLocalsLimit (constModule (.num (.int t)) (.intConst t b)) := by
  intro f hf
  simp only [constModule, List.mem_singleton] at hf
  subst hf
  change 0 ≤ Binary.Core.Decode.maxLocals
  decide

/-- **Bytes, source and compile for the `i64` constant**, every stage named, no premise. -/
theorem constI64_bytes_source_compile (b : BitVec 64) :
    ∃ bs ls lc, encodeModule? (constI64 b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constModuleAst .i64 (Convert.intLit .i64 b)) ∧
      Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) =
        .ok (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")) ∧
      parseString (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")) =
        .ok (constI64AstAt b ls lc) ∧
      RoundTrip.compileCore (constI64AstAt b ls lc) = .ok (constI64 b) ∧
      (RoundTrip.compileCore (constI64AstAt b ls lc) >>= encodeModule?) = .ok bs := by
  obtain ⟨bs, henc⟩ := encodeModule_ok .i64 b
  obtain ⟨s, ls, lc, hr, hp⟩ := parseString_render_constI64_located b
  have hs : s = constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)") := by
    rw [render_constI64] at hr; cases hr; rfl
  subst hs
  have hc := compileCore_constI64AstAt b ls lc
  refine ⟨bs, ls, lc, henc,
    decompileBytes_of_encoded_decompile (decompile_constI64 b) (withinLocalsLimit .i64 b) henc,
    render_constI64 b, hp, hc, ?_⟩
  rw [hc]
  exact henc

/-- The encoder's own bytes decode back as the module. -/
theorem decode_constI64_of_encoded (b : BitVec 64) {bs : List UInt8}
    (henc : encodeModule? (constI64 b) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = some (constI64 b) :=
  Binary.Core.decode?_encodeModule? henc (withinLocalsLimit .i64 b)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntEncode
