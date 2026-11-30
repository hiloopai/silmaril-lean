module

public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.Thms
public import Silmaril.SSA.SeaOfNodes.Diamond.MLIR.Thms

public section

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL.Proofs

open Silmaril.Machine.Lir (Memory Word)
open Silmaril.SSA.SeaOfNodes.Diamond

theorem lower_returns_iff_mlir {sigs : List (List PortTy)} (g : WordDiamond sigs) (x y : Word)
    (initial final : Memory) (returned : List Word) :
    (lower g).oracle 0 [x, y] initial returned final ↔
      returned = [MLIR.denote model g (entry x y)] ∧ final = initial := by
  rw [lower_returns_iff]
  constructor
  · rintro ⟨value, run, rfl, memory⟩
    have result := (MLIR.returns_iff_denote model g (entry x y) value).mp run
    exact ⟨congrArg (fun word : Word => [word]) result.symm, memory⟩
  · rintro ⟨result, memory⟩
    exact ⟨_, (MLIR.returns_iff_denote model g (entry x y) _).mpr rfl, result, memory⟩

end Silmaril.Machine.SeaOfNodes.Diamond.RTL.Proofs
