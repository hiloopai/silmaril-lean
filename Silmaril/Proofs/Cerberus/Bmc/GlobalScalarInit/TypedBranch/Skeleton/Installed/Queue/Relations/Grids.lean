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
private theorem first_checked : AllTrue extended chosen first :=
  sound (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pscBase_checked : AllTrue extended chosen pscBase :=
  sound (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem scb_checked : AllTrue extended chosen scb :=
  sound (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem middle_checked : AllTrue extended chosen middle :=
  sound (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem finalGrids_checked : AllTrue extended chosen finalGrids :=
  sound (by decide +kernel)

theorem grids : AllTrue extended chosen bulk :=
  join (join (join (join first_checked pscBase_checked) scb_checked) middle_checked) finalGrids_checked

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
