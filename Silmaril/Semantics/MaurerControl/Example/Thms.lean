module

public import Silmaril.Semantics.MaurerControl.Example.Defs
public import Silmaril.Semantics.MaurerControl.Thms
import Silmaril.Proofs.Semantics.MaurerControl.Example

/-! The least model recovers from the fault. Changing only the first reply
cell selects a continuation whose transition the least model omits. -/

public section

namespace Silmaril.Semantics.MaurerControl.Example

open MaurerUB.Examples Action MaurerWP.Partial

theorem feasible : Satisfies machine recovery :=
  fun _ => ⟨recovered, Proofs.reference, rfl⟩

/-- The first signal is defined under both names. Signaling again at the
fault state is UB, which matters only when the first action reads the error cell. -/
theorem conditional :
    let L := leastMachine machine (paths machine recovery feasible)
    eval L (program signal) ok = some recovered ∧ L.step signal fault = none ∧
      L.reply signalAndCheckError ok = some true ∧
      eval L (program signalAndCheckError) ok = none :=
  Proofs.conditional feasible

end Silmaril.Semantics.MaurerControl.Example
