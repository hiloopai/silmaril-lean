module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSection

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encExportSection_tree_eq (t : IntType) (e : OpTree) :
    encVec encExport (treeMod t (e.code t)).exports =
        .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) ∧
      encSection 7 1 (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
        .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
          (encU 1 ++ [3, 114, 117, 110, 0, 0])) := by
  have hr : "run".toUTF8.data.toList = [114, 117, 110] := by
    with_unfolding_all decide
  constructor
  · simp only [treeMod, encVec, encList, encExport, encName, encIdx,
      List.length_cons, List.length_nil, Except.bind, Except.pure, bind, pure]
    rw [hr]
    have h1 : encU32 1 = .ok (encU 1) := by unfold encU32; rfl
    have h3 : encU32 3 = .ok (encU 3) := by unfold encU32; rfl
    simp only [List.length_cons, List.length_nil, h1, h3]
    simp [encU, Idx.toNat]
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · rfl
    · rename_i h
      exfalso
      apply h
      simp [encU]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSection
