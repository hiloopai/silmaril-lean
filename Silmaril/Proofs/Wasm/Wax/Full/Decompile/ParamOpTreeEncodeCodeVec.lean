module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EncodeComposeThms
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVec

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem encCodeVec_tree_eq (t : IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) := by
  obtain ⟨body, hbody, hcode⟩ := encCode_tree_eq t e hsize
  refine ⟨body, hbody, ?_⟩
  simp only [treeMod, List.length_cons, List.length_nil, encVec, encList, hcode,
    Except.bind, Except.pure, bind, pure]
  simp [encU32]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVec
