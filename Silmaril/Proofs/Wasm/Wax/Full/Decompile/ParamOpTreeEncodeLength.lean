module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthDefs
public import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encU_fin2 (k : Fin 2) : encU k.val = [UInt8.ofNat k.val] := by
  rw [encU.eq_1]
  simp [show k.val < 128 by omega]

theorem encInstrs_tree_bound (t : IntType) :
    ∀ e : OpTree, ∃ bs, encInstrs (e.code t) = .ok bs ∧ bs.length ≤ instrBound e
  | .param k => by
      refine ⟨[0x20, UInt8.ofNat k.val], ?_, ?_⟩
      · simp only [OpTree.code, encInstrs, encInstr, encIdx]
        rw [show ({value := ⟨k.val, by omega⟩} : Idx .local).toNat = k.val by rfl,
          encU_fin2]
        rfl
      · rfl
  | .bin o a b => by
      obtain ⟨ba, ha, hba⟩ := encInstrs_tree_bound t a
      obtain ⟨bb, hb, hbb⟩ := encInstrs_tree_bound t b
      have hop : encInstrs [.intBinOp t o] =
          .ok [intTypeBase t (0x6A + intBinOff o) (0x7C + intBinOff o)] := by
        rfl
      have htail := encInstrs_append_ok hb hop
      have hwhole := encInstrs_append_ok ha htail
      refine ⟨ba ++ bb ++ [intTypeBase t (0x6A + intBinOff o) (0x7C + intBinOff o)], ?_, ?_⟩
      · simp only [OpTree.code]
        rw [show OpTree.code t a ++ OpTree.code t b ++ [.intBinOp t o] =
          OpTree.code t a ++ (OpTree.code t b ++ [.intBinOp t o]) by simp [List.append_assoc]]
        simpa only [List.append_assoc] using hwhole
      simp only [instrBound]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem encExpr_tree_bound (t : IntType) (e : OpTree) :
    ∃ bs, encExpr (e.code t) = .ok bs ∧ bs.length ≤ instrBound e + 1 := by
  obtain ⟨body, hbody, hlen⟩ := encInstrs_tree_bound t e
  refine ⟨body ++ [0x0B], ?_, ?_⟩
  · simp [encExpr, hbody]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem encInstrs_tree (t : IntType) (e : OpTree) :
    ∃ bs, encInstrs (e.code t) = .ok bs := by
  obtain ⟨bs, hbs, _⟩ := encInstrs_tree_bound t e
  exact ⟨bs, hbs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode
