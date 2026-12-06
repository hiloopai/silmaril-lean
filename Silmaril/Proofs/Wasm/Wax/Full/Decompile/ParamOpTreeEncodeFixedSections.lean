module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSectionThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSectionThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSectionThms
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFixedSections

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem fixedSections_tree_eq (t : IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    (∃ typeBody, encVec encRecType (treeMod t (e.code t)).types = .ok typeBody ∧
      encSection 1 1 typeBody = .ok ([1] ++ encU typeBody.length ++ typeBody)) ∧
    (encVec (fun f : Func => pure (encIdx f.type)) (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU 0) ∧
      encSection 3 1 (encU 1 ++ encU 0) =
        .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0))) ∧
    (∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)))) := by
  refine ⟨encTypeSection_tree_eq t e, encFuncSection_tree_eq t e,
    encCodeSection_tree_eq t e hsize⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFixedSections
