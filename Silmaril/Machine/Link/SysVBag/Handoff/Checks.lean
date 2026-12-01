module

import Silmaril.Machine.DriverBag.Lir.Thms
import Silmaril.Machine.DriverBag.Thms
import Silmaril.Machine.Link.SysVBag.Thms

namespace Silmaril.Machine.Link.SysVBag.Handoff

open Silmaril.Semantics.TrackA.Interaction (Signature)
open Silmaril.Machine.DriverBag

variable {Exports : Signature.{0, 0}} {Method R Hook Concrete Abstract Client Event Obs : Type}

/-- Use one exported driver method. The request to this entry carries its
initial client state, allowing the guarantee to depend on that state. -/
private def canonical (bag : Lir.Bag Method R) (link : Lir.Installation R)
    (watch : Lir.FuncId → Option Hook) (q : Exports.Request)
    (iface : LirInterface Exports Method Hook Concrete Event) (symbol : Silmaril.Formats.ELF.NameBytes)
    (pre : Client → Lir.Memory → Prop)
    (observe : Client → Lir.Memory → List (Lir.Receipt Hook) → List Lir.Word → Lir.Memory → Obs)
    (guarantee : Client → Obs → Prop) : Canonical Client Method R Hook Obs :=
  ⟨bag, link, iface.method q, symbol, fun _ => watch, fun _ => iface.args q, pre, observe, guarantee⟩

/-- The existing driver refinement and Lir validation supply the upstream
result. The machine-facing adapter needs its own admission and observation maps. -/
example [DecidableEq R] {abstract : Behavior Exports Abstract Event} {high : Behavior Exports Concrete Event}
    {spec : DriverBag.Contract Exports Client Event}
    {related : Concrete → Abstract → Prop} {rep : Abstract → Client → Prop}
    (correct : spec.Correct abstract rep) (refines : Refines high abstract related)
    {bag : Lir.Bag Method R} {link : Lir.Installation R} {watch : Lir.FuncId → Option Hook}
    {iface : LirInterface Exports Method Hook Concrete Event}
    (valid : LirValidation high bag link watch iface) (q : Exports.Request)
    (symbol : Silmaril.Formats.ELF.NameBytes) {pre : Client → Lir.Memory → Prop}
    {observe : Client → Lir.Memory → List (Lir.Receipt Hook) → List Lir.Word → Lir.Memory → Obs}
    {guarantee : Client → Obs → Prop}
    (admission : ∀ v mem, pre v mem → ∃ s, iface.represents mem s ∧
      (∃ a, related s a ∧ rep a v) ∧ spec.requires q v)
    (adequacy : ∀ v mem calls values out,
      (∃ log result final v', iface.observes q mem calls values out log result ∧
        iface.represents out final ∧ (∃ a, related final a ∧ rep a v') ∧ spec.allows q v log result v') →
      guarantee v (observe v mem calls values out))
    {NativeHook : Type} {native : View Client NativeHook Obs} {address : Nat}
    {image : Silmaril.Machine.Link.Contract.Image}
    (compiled : Compiles (canonical bag link watch q iface symbol pre observe guarantee) native address image) :
    Spec.Total address (native.spec guarantee) image := by
  apply compiled.sound
  apply Canonical.Contract.of_refinement (entry := fun v mem h => admission v mem h)
    (installed := valid.installed) (imports := fun _ => valid.imports)
  · exact fun v mem s ⟨represented, relatedEntry, ready⟩ =>
      valid.sound (correct.of_refines refines) represented relatedEntry ready
  · exact fun v mem _ calls values out _ observed => adequacy v mem calls values out observed

end Silmaril.Machine.Link.SysVBag.Handoff
