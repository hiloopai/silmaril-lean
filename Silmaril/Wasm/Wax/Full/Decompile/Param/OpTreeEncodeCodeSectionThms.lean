module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVecThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeBase
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeCodeSection

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The encoded singleton code-vector payload fits in a `u32` under the
explicit `instrBound + 8` margin. The margin accounts for the vector count,
the entry-size ULEB prefix, the empty-local byte, and the expression bytes. -/
theorem encCodeSection_tree_eq (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length < 2 ^ 32 ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeSection.encCodeSection_tree_eq t e hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
