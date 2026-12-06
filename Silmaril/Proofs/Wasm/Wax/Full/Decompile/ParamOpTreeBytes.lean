module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTree

@[expose] public section

/-! # Proofs: byte entry for every operator-tree module

This mirrors the constant template's byte-entry proofs (`ParamBytes`). The production reader's
completeness (`decode?_eq_some_iff'`, `Input.ofBytes_complete`) and the encoder's soundness
(`encodeModule?_sound`) are reused as they are. The decompile step is `decompile_treeMod`. The two
side conditions are validity, from the merged `validate_treeMod` and `exprC_code`, and the locals
limit, which holds because the function has no locals. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeBytes

open Silmaril.Wasm Silmaril.Wasm.Binary.Core Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem treeMod_valid (t : IntType) (e : OpTree) : Validation.ModuleValid (treeMod t (e.code t)) :=
  Validation.validate?_isSome_iff.mp (OpTreeP.validate_treeMod t _ (OpTreeP.exprC_code t e))

theorem treeMod_withinLocalsLimit (t : IntType) (e : OpTree) :
    Binary.Core.WithinLocalsLimit (treeMod t (e.code t)) := by
  intro f hf
  simp [treeMod] at hf
  subst f
  change 0 ≤ Decode.maxLocals
  decide

theorem decompileBytes_of_decode {t : IntType} {e : OpTree} {bytes : ByteArray}
    (hd : Binary.Core.Decode.decodeModule bytes = .ok (treeMod t (e.code t))) :
    Convert.decompileBytes bytes = .ok (treeAst t e) := by
  obtain ⟨v, hinput, hvm⟩ := Input.ofBytes_complete hd (treeMod_valid t e)
  unfold Convert.decompileBytes
  simp only [hinput]
  rw [hvm, decompile_treeMod]

theorem decompileBytes_of_encodes {t : IntType} {e : OpTree} {bytes : ByteArray}
    (he : Binary.Core.Encodes bytes.data.toList (treeMod t (e.code t))) :
    Convert.decompileBytes bytes = .ok (treeAst t e) := by
  apply decompileBytes_of_decode
  have hd : Binary.Core.decode? bytes = some (treeMod t (e.code t)) :=
    Binary.Core.decode?_eq_some_iff'.mpr ⟨he, treeMod_withinLocalsLimit t e⟩
  cases hdec : Binary.Core.Decode.decodeModule bytes with
  | error err => simp [Binary.Core.decode?, hdec] at hd
  | ok m =>
    simp [Binary.Core.decode?, hdec] at hd
    subst m
    rfl

theorem decompileBytes_of_encoded {t : IntType} {e : OpTree} {bs : List UInt8}
    (henc : Binaryen.Exe.encodeModule? (treeMod t (e.code t)) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (treeAst t e) := by
  apply decompileBytes_of_encodes
  rw [toArray_data]
  exact Binaryen.Exe.encodeModule?_sound henc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeBytes
