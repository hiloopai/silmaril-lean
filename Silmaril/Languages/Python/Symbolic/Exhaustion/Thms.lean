module

public import Silmaril.Languages.Python.Symbolic.Exhaustion.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.Exhaustion

public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion
open Core.Closure Machine.Exhaustion Semantics.SOS

theorem step_iff_derivation (before after : Memory) (reply : Generator.Reply) :
    Machine.Exhaustion.Step before reply after ↔ Derives rules (.step before reply after) :=
  Proofs.step_iff_derivation before after reply

theorem invalid_not_step {heap : Heap} {frame : Generator.Frame} {active : Generator.Loop}
    (suspended : frame.loop = some active)
    (invalid : Iterator.rangeCursor? heap .iterator ⟨active.iterator⟩ = none)
    (reply : Generator.Reply) (after : Memory) :
    ¬ Machine.Exhaustion.Step ⟨heap, frame⟩ reply after := Proofs.invalid_not_step suspended invalid reply after

theorem live_not_step {heap : Heap} {frame : Generator.Frame} {active : Generator.Loop}
    {cursor : Iterator.RangeCursor} (suspended : frame.loop = some active)
    (recognized : Iterator.rangeCursor? heap .iterator ⟨active.iterator⟩ = some cursor)
    (live : cursor.advance ≠ none) (reply : Generator.Reply) (after : Memory) :
    ¬ Machine.Exhaustion.Step ⟨heap, frame⟩ reply after :=
  Proofs.live_not_step suspended recognized live reply after

theorem actual_continuation {frame : Generator.Frame} {active : Generator.Loop}
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    ∃ next, Generator.decide frame = .ok (.request (.pull active.iterator) next) ∧
      next .exhausted = .ok (resume frame) := Proofs.actual_continuation suspended waiting

end Silmaril.Languages.Python.Symbolic.Exhaustion
