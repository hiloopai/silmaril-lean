module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Packet
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue

open Packet

/-- Every accepted root elaborates and its sorted denotation is true. -/
theorem sound {fs : Table} {c : Extension} {rs : Rows} (h : check fs c rs = true) :
    AllTrue fs c rs := Proofs.sound h

/-- The original typed bodies are retained and calls agree for all
arguments, including inputs never demanded by the queue. -/
theorem preserves {ds : Rows} {fs : Table} (h : interpret ds = some fs) :
    Preserves fs ds := Proofs.preserves h

/-- Exact zero-based coverage, including 490 and 497 once each. -/
theorem coverage :
    roots.map Prod.fst = slots ∧ slots.Pairwise (· < ·) ∧ slots.length = 525 ∧
    outside.length = 1189 ∧ ∀ i, i ∈ outside ↔ i < 1714 ∧ i ∉ slots :=
  Proofs.inventory

/-- Closed instance over the reified trees. The same 28 definitions and
one SC clock extension are used throughout. -/
theorem certified :
    display.length = 28 ∧ interpret display = some table ∧
    Preserves table display ∧ AllTrue table chosen roots :=
  ⟨rfl,Proofs.interpreted,preserves Proofs.interpreted,Proofs.satisfied⟩

/-- Transport to the original ordered input positions, with exact tree
matches before evaluation and the earlier certificate still attached. -/
theorem accepted {ins gen defs} {t : Tape} (h : attach ins gen defs = some t) :
    Accepted ins gen defs t := Proofs.accepted h

/-- The two inverse results are projected via aid. Changing the null
selector leaves this observation unchanged but fails the field block. -/
theorem observations :
    readout table chosen = some observed ∧ readout table counter = some observed ∧
    ¬ AllTrue table counter fields :=
  ⟨Proofs.observations.1,Proofs.observations.2,Proofs.counterexample⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
