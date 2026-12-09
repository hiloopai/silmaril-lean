module

public import Silmaril.Languages.Python.Symbolic.LivePull.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.LivePull

public section
namespace Silmaril.Languages.Python.Symbolic.LivePull
open Core.Closure Machine.LivePull Semantics.SOS

theorem step_iff_derivation (before after : Memory) (reply : Generator.Reply) :
    Machine.LivePull.Step before reply after ↔ Derives rules (.step before reply after) :=
  Proofs.step_iff_derivation before after reply

theorem undefined_not_step {heap reached : Heap} {frame residual : Generator.Frame}
    {active : Generator.Loop} {value : Int} {fault : Generator.Fault}
    (suspended : frame.loop = some active)
    (undefined : (continuation frame active).write active.target (.int value) = .error fault) :
    ¬ Machine.LivePull.Step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩ :=
  Proofs.undefined_not_step suspended undefined

theorem heap_delta {heap reached : Heap} {address : Nat} {next : Iterator.RangeCursor}
    (written : heap.write ⟨address⟩ (.rangeState .iterator next) = some reached) :
    reached.next = heap.next ∧ reached.globalWrites = heap.globalWrites ∧
      reached.keywordOwners = heap.keywordOwners ∧
      reached.contents address = some (.rangeState .iterator next) ∧
      ∀ other, other ≠ address → reached.contents other = heap.contents other := Proofs.heap_delta written

end Silmaril.Languages.Python.Symbolic.LivePull
