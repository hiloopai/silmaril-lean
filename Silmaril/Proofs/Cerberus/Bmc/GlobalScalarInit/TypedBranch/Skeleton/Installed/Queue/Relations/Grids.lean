module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
open Packet

private theorem join {xs ys : Rows} (x : AllTrue extended chosen xs)
    (y : AllTrue extended chosen ys) : AllTrue extended chosen (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (x r) (y r)

-- Bound individual kernel reductions. Each block invokes the same
-- elaborator and interpreter on its complete pre-substitution trees.
set_option maxRecDepth 4096 in
theorem grids : AllTrue extended chosen bulk := by
  have a : AllTrue extended chosen first := sound (by decide +kernel)
  have b : AllTrue extended chosen pscBase := sound (by decide +kernel)
  have c : AllTrue extended chosen scb := sound (by decide +kernel)
  have d : AllTrue extended chosen middle := sound (by decide +kernel)
  have e : AllTrue extended chosen finalGrids := sound (by decide +kernel)
  exact join (join (join (join a b) c) d) e

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
