module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeEncode

@[expose] public section

/-! # Proofs: the shared `if` model's Wasm binary input -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP (code_toX ty_toX xBound_toX)

/-! ## Byte entry -/

theorem iMod_withinLocalsLimit (c a b : BTree) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (iMod c a b) := by
  simp [Silmaril.Wasm.Binary.Core.WithinLocalsLimit, iMod, iFns, etreesMod, etreesModL, embedL,
    EFn.toL]

theorem decompileBytes_iMod_of_encodes {c a b : BTree} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (iMod c a b)) :
    Convert.decompileBytes bytes = .ok (iAst c a b) :=
  decompileBytes_of_encodes_decompile (decompile_i c a b) (iMod_withinLocalsLimit c a b) he

theorem decompileBytes_iMod_of_encoded {c a b : BTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (iMod c a b) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (iAst c a b) :=
  decompileBytes_of_encoded_decompile (decompile_i c a b) (iMod_withinLocalsLimit c a b) henc

/-! ## The `XTrees` embedding and encoder success -/

theorem iMod_eq_x (c a b : BTree) : iMod c a b = xtreesModL [("run", iFnX c a b)] := by
  have hc : (iFnX c a b).toB.code =
      (ETree.ite (.int .i32) (c.toE .i32) (a.toE .i32) (b.toE .i32)).code := by
    simp [XFnL.toB, iFnX, XTree.code, ETree.code, code_toX]
  unfold iMod iFns etreesMod etreesModL xtreesModL bfnMod
  simp only [embedL, EFn.toL, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, hc]
  rfl

theorem xtypesOk_i (c a b : BTree) : xtypesOkL [("run", iFnX c a b)] = true := by
  simp [xtypesOkL, iFnX, XTree.ty?, ty_toX]

theorem codeBound_i (c a b : BTree) : xModCodeBound [("run", iFnX c a b)] = iEncBound c a b := by
  simp [xModCodeBound, xCodeEntryBound, localsBound, xsetsBound, iFnX, xBound, xBound_toX,
    iEncBound]
  omega

theorem encodeModule_i (c a b : BTree) (hb : iEncBound c a b < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (iMod c a b) = .ok bs := by
  rw [iMod_eq_x]
  refine xtreesModL_encodeModule_ok_of_bounds_xtypesOkL _ (xtypesOk_i c a b)
    (by simp [xModTypeBound, xTypeEntryBound, iFnX]) ?_ (by rw [codeBound_i]; exact hb)
  simp [xModExportBound, xExportEntryBound]; decide

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes
