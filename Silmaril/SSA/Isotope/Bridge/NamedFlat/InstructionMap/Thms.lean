module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Flat.InstructionMap.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.InstructionMap

/-! # Relabelling the executable named lexical elaboration -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe u w
variable {V K : Type w} {F G : Type u} {n : Nat} [DecidableEq V] [DecidableEq K]

theorem elaborateAt_eq (g : CFG V K F) (exits : List K) (captures : Fin n → V) :
    elaborateAt g exits captures g.blocks.length rfl = elaborate g exits captures :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.elaborateAt_eq g exits captures

omit [DecidableEq V] in
/-- Primitive relabelling preserves first-match numbering for both
internal labels and the ordered exits. -/
theorem labelIndex_mapOp (f : F → G) (g : CFG V K F) (exits : List K) (label : K) :
    (labelIndex (g.mapOp f).blocks exits label).map Fin.val = (labelIndex g.blocks exits label).map Fin.val := by
  rw [CFG.mapOp, Proofs.SSA.Isotope.Bridge.NamedFlat.labelIndex_map f]
  simp only [Option.map_map, Function.comp_def, Fin.val_cast]

/-- The elaborator preserves acceptance and failure under primitive
relabelling. The common count identifies the original positional indices. -/
theorem elaborateAt_mapOp (f : F → G) (g : CFG V K F) (exits : List K)
    (captures : Fin n → V) (count : Nat) (len : g.blocks.length = count)
    (mappedLen : (g.mapOp f).blocks.length = count) :
    elaborateAt (g.mapOp f) exits captures count mappedLen =
      (elaborateAt g exits captures count len).map (LambdaSSA.FiniteCFG.mapInstr f) :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.elaborateAt_mapOp f g exits captures count len mappedLen

end Silmaril.Isotope.Bridge.NamedFlat
