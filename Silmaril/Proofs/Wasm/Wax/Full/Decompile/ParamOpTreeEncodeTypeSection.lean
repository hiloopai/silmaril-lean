module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSection

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encTypeSection_tree_eq (t : IntType) (e : OpTree) :
    ∃ body, encVec encRecType (treeMod t (e.code t)).types = .ok body ∧
      encSection 1 1 body = .ok ([1] ++ encU body.length ++ body) := by
  refine ⟨encU 1 ++ [0x60] ++ encU 2 ++
      [encIntType t, encIntType t] ++ encU 1 ++ [encIntType t], ?_, ?_⟩
  · simp [treeMod, encVec, encList, encRecType, encSubType, encCompType, encFuncType,
      encValType, encU32, encU]
    rfl
  · unfold encSection
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, encU32]
    split
    · rfl
    · rename_i h
      exfalso
      apply h
      simp [encU]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSection
