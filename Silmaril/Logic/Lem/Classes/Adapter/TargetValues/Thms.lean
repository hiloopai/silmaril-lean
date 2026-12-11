module

public import Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.TargetValues
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Actual selected values and unavailable imports of classes3.lem -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.TargetValues
open Core Elaboration
open scoped Shallow

theorem linked (isa : Bool) : Standard.linkSources (target isa) _ = .ok (project isa) :=
  files.standard_ok _

theorem selected (isa : Bool) :
    fields isa = some (["method_all", "method_hol", "method_isa", "method_coq"],
      ["method_all", if isa then "method_isa" else "method_hol"]) := by cases isa <;> lem_rfl

theorem constrained (isa : Bool) :
    (declarations isa).context.qualified.lookup ["Client", "call"] = some (signature isa) ∧
      ((project isa).development.world.lookup ["Client", "call"]).map Sigma.fst = some (signature isa).lower := by
  cases isa <;> constructor <;> lem_rfl

theorem omitted (isa : Bool) :
    (project isa).development.world.vacant ["Classes3", "method_coq"] = true ∧
      (project isa).development.world.vacant ["Classes3", if isa then "method_hol" else "method_isa"] = true := by
  cases isa <;> constructor <;> lem_rfl

theorem coq_type_only (isa : Bool) :
    (names isa).unavailable ["Classes3", "inst_coq"] = some sig ∧
      (project isa).development.world.vacant ["Classes3", "inst_coq"] = true := by
  cases isa <;> constructor <;> lem_rfl

theorem hol_type_only_on_isabelle :
    (names true).unavailable ["Classes3", "inst_hol"] = some sig ∧
      (project true).development.world.vacant ["Classes3", "inst_hol"] = true := by
  constructor <;> lem_rfl

theorem common_value (isa x : Bool) : common isa x = 0 :=
  Proofs.common_value isa x

theorem own_value (isa x : Bool) : own isa x = if isa then 1 else 2 :=
  Proofs.own_value isa x

end Silmaril.Logic.Lem.Classes.Adapter.TargetValues
