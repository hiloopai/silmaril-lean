module

public import Silmaril.SSA.MLIRSSA.CF.Enumeration.Defs
import Silmaril.Proofs.SSA.MLIRSSA.CF.Enumeration.Names

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Cfg)

theorem layout_eq_packet (A : List Width) : layout A = packet A.get :=
  Proofs.MLIRSSA.CF.layout_eq_packet A

namespace Relabel

variable {L K : List Width → Type} {I R : List Width} {O : OpSignature} (f : Relabel L K)

theorem cfg_inverse (g : Cfg O L I R) : f.inverse.cfg (f.cfg g) = g :=
  Proofs.MLIRSSA.CF.cfg_inverse f g

/-- Relabelling internal destinations is reversible even on raw syntax. -/
def graphs : Cfg O L I R ≃ Cfg O K I R where
  toFun := f.cfg
  invFun := f.inverse.cfg
  left_inv := f.cfg_inverse
  right_inv := f.inverse.cfg_inverse

/-- The ordered argument lists and every block budget are preserved. -/
theorem run (g : Cfg O L I R) (ev : Eval O) (n : Nat) (x : Env I) :
    (f.cfg g).run ev n x = g.run ev n x :=
  Proofs.MLIRSSA.CF.runBlock_cfg f ev g x n g.entry x

end Relabel
end Silmaril.MLIRSSA.CF
