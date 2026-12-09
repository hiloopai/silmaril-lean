module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeAdmission

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem opTree_code_dataIdxs (t : IntType) :
    ∀ e : OpTree, (e.code t).flatMap Instr.dataIdxs = [] := by
  intro e
  induction e with
  | param k => simp [OpTree.code, Instr.dataIdxs]
  | bin o a b iha ihb =>
    simp [OpTree.code, Instr.dataIdxs, iha, ihb]

theorem treeMod_encode_admitted (t : IntType) (e : OpTree) :
    ((true && !(treeMod t (e.code t)).data.isEmpty) ||
      (codesDataIdxs ((treeMod t (e.code t)).funcs.map fun f => (f.locals, f.body))).isEmpty) = true := by
  simp [treeMod, codesDataIdxs, Expr.dataIdxs, opTree_code_dataIdxs t]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeAdmission
