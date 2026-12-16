module

public import Silmaril.SSA.MLIRSSA.CF.Graph.Thms
public import Silmaril.Calculi.SSABridge.LabelModel.Thms

/-! Native λSSA execution under the operation model induced by MLIR Basic CF. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open Isotope (Value)
open Calculi.SSABridge (Op recordRegion)
open Calculi.SSABridge.Relational (Atom pack)

variable {O : OpSignature} {I R : List Width} {D : List (List Width)}

abbrev Native (O : OpSignature) := Isotope.LambdaSSA.Region (Op (vocab O))

def native (g : Graph O D I R) : Native O := recordRegion (lexical g).tr

def wordPacket (ev : Eval O) (vs : Env R) : Value (Atom (interp ev)) :=
  pack (interp ev) (layout R) (payload vs)

def jumps (ev : Eval O) (r : Native O) (x : Env I) (l : Nat) (v : Value (Atom (interp ev))) : Prop :=
  Isotope.LambdaSSA.Semantics.Region.Eval (Calculi.SSABridge.Relational.step (interp ev))
    (Isotope.Morphism.SSAIter.envOfBound
      (Calculi.SSABridge.Relational.environment (interp ev) [layout I] (initial ev x))) r () l v ()

end Silmaril.MLIRSSA.CF
