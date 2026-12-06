module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encInstrs_tree (t : IntType) :
    ∀ e : OpTree, ∃ bs, encInstrs (e.code t) = .ok bs
  | .param k => by
      refine ⟨[0x20] ++ encU k.val, ?_⟩
      simp [OpTree.code, encInstrs, encInstr, encIdx]
      rfl
  | .bin o a b => by
      obtain ⟨ba, ha⟩ := encInstrs_tree t a
      obtain ⟨bb, hb⟩ := encInstrs_tree t b
      have hop : encInstrs [.intBinOp t o] =
          .ok [intTypeBase t (0x6A + intBinOff o) (0x7C + intBinOff o)] := by
        rfl
      refine ⟨ba ++ bb ++ [intTypeBase t (0x6A + intBinOff o) (0x7C + intBinOff o)], ?_⟩
      change encInstrs (OpTree.code t a ++ OpTree.code t b ++ [.intBinOp t o]) = _
      rw [show OpTree.code t a ++ OpTree.code t b ++ [.intBinOp t o] =
          OpTree.code t a ++ (OpTree.code t b ++ [.intBinOp t o]) by simp [List.append_assoc]]
      have htail := encInstrs_append_ok hb hop
      have hwhole := encInstrs_append_ok ha htail
      simpa only [List.append_assoc] using hwhole

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode
