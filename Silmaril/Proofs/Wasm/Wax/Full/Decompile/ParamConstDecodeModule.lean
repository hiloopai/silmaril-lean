module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstCodeComposeThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound
public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Mathlib.Tactic.Convert

@[expose] public section

/-! # Production decoding of the explicit `constI32` bytes

The bytes are the header, the fixed type, function and export sections, and the code
section of #8846 around the expression bytes `body` of `[i32.const b]`. They encode
`constI32 b` in the specification's binary grammar (`Binary.Core.Encodes`). The derivation
is built from the encoder's per-field soundness lemmas: fixed sections from their closed
encoder equations, and the code section from `constI32_codes_section_eq`. The production
decoder `Binary.Core.Decode.decodeModule` then returns `constI32 b`, by its completeness
theorem, which reads the variable signed-LEB payload. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstDecodeModule

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The explicit bytes, for expression bytes `body`. -/
def bytesOf (body : List UInt8) : List UInt8 :=
  header ++ [1, 5, 1, 0x60, 0, 1, 0x7F] ++ [3, 2, 1, 0] ++ [7, 7, 1, 3, 114, 117, 110, 0, 0] ++
    ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)))

theorem encSection_zero {n : UInt8} {body : List UInt8} : encSection n 0 body = .ok [] := by
  unfold encSection; simp; rfl

theorem empty_section {α : Type} {G : Bytes → List α → Prop} {n : UInt8} :
    Section n G [] [] :=
  encSection_sound (count := 0) (body := []) (fun h => (h rfl).elim) (fun _ => rfl)
    encSection_zero

theorem hty_eq (b : BitVec 32) :
    encVec encRecType (constI32 b).types = .ok [1, 0x60, 0, 1, 0x7F] := by
  simp [constI32, encVec, encList, encRecType, encSubType, encCompType,
    encFuncType, encValType, encIntType, encU32, encU]
  rfl

theorem encU_small : encU 1 = [1] ∧ encU 0 = [0] ∧ encU 2 = [2] ∧ encU 3 = [3] ∧
    encU 5 = [5] ∧ encU 7 = [7] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem hs1_eq : encSection 1 1 [1, 0x60, 0, 1, 0x7F] = .ok [1, 5, 1, 0x60, 0, 1, 0x7F] := by
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
  split
  · simp only [Except.bind, Except.pure, bind, pure]
    change Except.ok ([1] ++ encU 5 ++ [1, 0x60, 0, 1, 0x7F]) = Except.ok [1, 5, 1, 0x60, 0, 1, 0x7F]
    rw [encU_small.2.2.2.2.1]
    rfl
  · rename_i h
    exact absurd (by decide) h

theorem hfn_eq (b : BitVec 32) :
    encVec (fun f : Func => pure (encIdx f.type)) (constI32 b).funcs = .ok [1, 0] := by
  have h1 : encU32 1 = .ok (encU 1) := by unfold encU32; rfl
  simp only [constI32, encVec, encList, encIdx, List.length_cons,
    List.length_nil, Except.bind, Except.pure, bind, pure, h1]
  simp [Idx.toNat, encU_small.1, encU_small.2.1]

theorem hs3_eq : encSection 3 1 [1, 0] = .ok [3, 2, 1, 0] := by
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
  split
  · simp only [Except.bind, Except.pure, bind, pure]
    change Except.ok ([3] ++ encU 2 ++ [1, 0]) = Except.ok [3, 2, 1, 0]
    rw [encU_small.2.2.1]
    rfl
  · rename_i h
    exact absurd (by decide) h

theorem hex_eq (b : BitVec 32) :
    encVec encExport (constI32 b).exports = .ok [1, 3, 114, 117, 110, 0, 0] := by
  have hr : "run".toUTF8.data.toList = [114, 117, 110] := by
    with_unfolding_all decide
  have h1 : encU32 1 = .ok (encU 1) := by unfold encU32; rfl
  have h3 : encU32 3 = .ok (encU 3) := by unfold encU32; rfl
  simp only [constI32, encVec, encList, encExport, encName, encIdx,
    List.length_cons, List.length_nil, Except.bind, Except.pure, bind, pure]
  rw [hr, h1]
  have hrun : ([114, 117, 110] : List UInt8).length = 3 := by decide
  rw [hrun, h3]
  simp only [Except.ok.injEq]
  rw [encU.eq_1]
  simp [encU, Idx.toNat]

theorem hs7_eq : encSection 7 1 [1, 3, 114, 117, 110, 0, 0] =
    .ok [7, 7, 1, 3, 114, 117, 110, 0, 0] := by
  unfold encSection
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
  split
  · simp only [Except.bind, Except.pure, bind, pure]
    change Except.ok ([7] ++ encU 7 ++ [1, 3, 114, 117, 110, 0, 0]) =
      Except.ok [7, 7, 1, 3, 114, 117, 110, 0, 0]
    rw [encU_small.2.2.2.2.2]
    rfl
  · rename_i h
    exact absurd (by decide) h

theorem constI32_encodes (b : BitVec 32) {body : List UInt8}
    (hbody : encExpr [.intConst .i32 b] = .ok body) :
    Encodes (bytesOf body) (constI32 b) := by
  obtain ⟨body', hbody', hcodes, hsec⟩ :=
    Silmaril.Wasm.Wax.Full.Decompile.Param.constI32_codes_section_eq b
  obtain rfl : body' = body := Except.ok.inj (hbody'.symm.trans hbody)
  have hty := hty_eq b
  have hs1 := hs1_eq
  have hfn := hfn_eq b
  have hs3 := hs3_eq
  have hex := hex_eq b
  have hs7 := hs7_eq
  have hTy : TypeSec Forms.all [1, 5, 1, 0x60, 0, 1, 0x7F] (constI32 b).types :=
    encSection_sound (fun _ => encVec_sound_id (fun _ _ _ hr => encRecType_sound hr) hty)
      (fun h0 => absurd h0 (by decide)) hs1
  have hFn : FuncSec [3, 2, 1, 0] ((constI32 b).funcs.map fun f => f.type) :=
    encSection_sound
      (fun _ => encVec_sound (g := fun f => f.type)
        (fun f _ b hb => by cases Except.ok.inj hb; exact encIdx_sound f.type) hfn)
      (fun h0 => absurd h0 (by decide)) hs3
  have hEx : ExportSec [7, 7, 1, 3, 114, 117, 110, 0, 0] (constI32 b).exports :=
    encSection_sound (fun _ => encVec_sound_id (fun _ _ _ he => encExport_sound he) hex)
      (fun h0 => absurd h0 (by decide)) hs7
  have hCo : CodeSec Forms.all _ ((constI32 b).funcs.map fun f => (f.locals, f.body)) :=
    encSection_sound
      (fun _ => encVec_sound (g := fun f => (f.locals, f.body))
        (fun _ _ _ hc => encCode_sound hc) hcodes)
      (fun h0 => absurd h0 (by decide)) hsec
  have hM := Core.Module.mk (F := Forms.all) Customs.nil hTy Customs.nil
    (empty_section (G := Vec (Core.Import Forms.all))) Customs.nil hFn
    Customs.nil (empty_section (G := Vec (Core.Table Forms.all))) Customs.nil
    (empty_section (G := Vec (Core.Mem Forms.all))) Customs.nil TagSec.absent
    Customs.nil (empty_section (G := Vec (Core.Global Forms.all))) Customs.nil hEx
    Customs.nil (startSec_sound (st := none) encSection_zero) Customs.nil
    (empty_section (G := Vec (Core.Elem Forms.all))) Customs.nil DataCntSec.absent
    Customs.nil hCo Customs.nil (empty_section (G := Vec (Core.Data Forms.all))) Customs.nil
    (fun n hn => by cases hn) (Or.inr (by simp [constI32, codesDataIdxs, Expr.dataIdxs, Instr.dataIdxs])) rfl
  convert hM using 1
  · simp [bytesOf, header, magic, version]
  · simp [constI32, zipFuncs]

/-- **Production decoding of the explicit `constI32` bytes.** -/
theorem decodeModule_constI32 (b : BitVec 32) {body : List UInt8}
    (hbody : encExpr [.intConst .i32 b] = .ok body) :
    Decode.decodeModule ⟨(bytesOf body).toArray⟩ = .ok (constI32 b) :=
  Decode.decodeModule_complete (constI32_encodes b hbody) (by
    intro f hf
    simp [constI32] at hf
    subst hf
    simp)

/-- The expression bytes of `[i32.const b]`: opcode `0x41`, the signed LEB128 of `b`, `end`. -/
theorem encExpr_constI32 (b : BitVec 32) :
    encExpr [.intConst .i32 b] = .ok ([0x41] ++ encS b.toInt ++ [0x0B]) := by
  simp [encExpr, encInstrs, encInstr, intTypeBase, bind, Except.bind, pure, Except.pure]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstDecodeModule
