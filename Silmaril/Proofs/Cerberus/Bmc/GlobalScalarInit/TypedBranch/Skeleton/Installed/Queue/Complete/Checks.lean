module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Packet

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs

theorem sound {fs : Table} {c : Extension} {rs : Rows} (h : verify fs c rs = true) :
    Satisfied fs c rs := by
  intro r hr
  exact (Option.any_eq_true _ _).mp (List.all_eq_true.mp h r hr)

set_option maxRecDepth 4096 in
theorem scalar_truth : Satisfied model chosen scalar := sound (by decide +kernel)

set_option maxRecDepth 4096 in
theorem loaded_truth : Satisfied model chosen (inverse ++ payloads) := sound (by decide +kernel)

set_option maxRecDepth 4096 in
theorem readout : sample model chosen = some expected := by decide +kernel

set_option maxRecDepth 4096 in
theorem display_order : displayRows.map Prod.fst = List.range 138 := by decide +kernel

set_option maxRecDepth 4096 in
theorem order : allRows.map Prod.fst = List.range 1714 := by
  simp only [allRows,List.map_append,List.map_take,List.map_drop,Relations.coverage.2.2.1]
  decide +kernel

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs
