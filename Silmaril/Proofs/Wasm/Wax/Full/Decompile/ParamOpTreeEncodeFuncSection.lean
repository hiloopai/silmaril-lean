module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSection

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encFuncSection_tree_eq (t : IntType) (e : OpTree) :
    encVec (fun f : Func => pure (encIdx f.type)) (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU 0) ∧
      encSection 3 1 (encU 1 ++ encU 0) =
        .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) := by
  constructor
  · simp only [treeMod, encVec, encList, encIdx, List.length_cons,
      List.length_nil, Nat.zero_add, Except.bind, Except.pure, bind, pure]
    have hu : encU32 1 = .ok (encU 1) := by
      unfold encU32
      rfl
    rw [hu]
    simp only [Except.ok.injEq, List.append_nil]
    simp [Idx.toNat]
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · rfl
    · rename_i h
      exfalso
      apply h
      simp [encU]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSection
