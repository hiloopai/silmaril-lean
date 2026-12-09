module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFixedSectionsThms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFixedSectionsTests

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (t : IntType) (e : OpTree) (hsize : instrBound e + 8 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encSection 10 1 (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) =
        .ok ([10] ++ encU (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)).length ++
          (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body))) := by
  obtain ⟨body, hbody, -, -, hsection⟩ := (fixedSections_tree_eq t e hsize).2.2
  exact ⟨body, hbody, hsection⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFixedSectionsTests
