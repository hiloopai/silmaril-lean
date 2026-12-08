module

public import Silmaril.Wasm.V1.SOS.Transport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.Transport

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Transport
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

theorem step_lime {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) {a b : Config H}
    (h : Step src a b) : Silmaril.Wasm.Lime1.Execution.Step lime a.toLime b.toLime := Proofs.step_lime hosts h

theorem steps_lime {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) {a b : Config H}
    (h : Steps src a b) : Silmaril.Wasm.Lime1.Execution.Steps lime a.toLime b.toLime := Proofs.steps_lime hosts h

/-- One native step gives one or more Core steps, not a step-count equality. -/
theorem step_core {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core)
    {a b : Config H} {c : Silmaril.Wasm.Execution.Core.Config H}
    (h : Step src a b) (hs : CoreRelated a c) :
    ∃ d, Relation.TransGen (Silmaril.Wasm.Execution.Core.Step .spec core) c d ∧ CoreRelated b d :=
  Proofs.step_core hl hc h hs

theorem steps_core {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core)
    {a b : Config H} {c : Silmaril.Wasm.Execution.Core.Config H}
    (h : Steps src a b) (hs : CoreRelated a c) :
    ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec core c d ∧ CoreRelated b d :=
  Proofs.steps_core hl hc h hs

/-- Forward infinite-trace transport; not reflection or a converse exclusion theorem. -/
theorem divergence {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core)
    {a : Config H} {c : Silmaril.Wasm.Execution.Core.Config H}
    (h : Diverges src a) (hs : CoreRelated a c) :
    Silmaril.Wasm.Lime1.Execution.Diverges lime a.toLime ∧
      Silmaril.Wasm.Execution.Core.Diverges .spec core c := Proofs.divergence hl hc h hs

/-- The actual prepared family trace, with native source proof rather than assumed execution. -/
theorem lime_trace {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) (s : Store H) (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.Steps lime (initial s n).toLime (final s n).toLime :=
  Proofs.lime_trace hosts s n

theorem lime_instantiation {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) (s : Store H) (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.Instantiation lime (s.mapCode Func.toLime)
      (TrapStart.sourceModule n).toLime [] ((TrapStart.prepared s n).store.mapCode Func.toLime)
      (TrapStart.prepared s n).module .trap := Proofs.lime_instantiation hosts s n

theorem source_trap {H : Type} (src : HostSemantics H) (s : Store H) (n : Nat) :
    Behaviour.traps ∈ behavioursOf src (initial s n) := Proofs.source_trap src s n

/-- Concrete mapped initial configurations satisfy all Core simulation well-formedness premises. -/
theorem empty_wf {H : Type} (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.ConfigWF (initial ({} : Store H) n).toLime := Proofs.empty_wf n

theorem empty_bounds {H : Type} (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.InstantiationBounds ({} : Silmaril.Wasm.Lime1.Execution.Store H)
      (TrapStart.sourceModule n).toLime := Proofs.empty_bounds n

/-- Actual Core trace from the mapped native initial image; no target run premise. -/
theorem core_trace {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec core (initial ({} : Store H) n).toLime.toCore d ∧
      CoreRelated (final ({} : Store H) n) d ∧ d.code = [.trap] := Proofs.core_trace hl hc n

theorem core_trap {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec core
      (initial ({} : Store H) n).toLime.toCore := Proofs.core_trap hl hc n

/-- Exact state retained modulo the existing Core erasure; no unnormalized equality claimed. -/
theorem core_residual {H : Type} {s : Store H} {n : Nat}
    {d : Silmaril.Wasm.Execution.Core.Config H} (hs : CoreRelated (final s n) d) :
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (final s n).toLime.store.toCore ∧
    Silmaril.Wasm.Lime1.Execution.ToCore.Frame.erase d.frame = (final s n).toLime.frame.toCore ∧
    d.code = [.trap] := Proofs.core_residual hs

/-- Existing Core instantiation bridge, with all bounds discharged for the empty-store family. -/
theorem core_instantiation {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    ∃ c d, Silmaril.Wasm.Execution.Core.Instantiate .spec core
      ({} : Silmaril.Wasm.Lime1.Execution.Store H).toCore (TrapStart.sourceModule n).toLime.toCore [] c ∧
      Silmaril.Wasm.Execution.Core.Steps .spec core c d ∧ d.code = [.trap] ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (final ({} : Store H) n).toLime.store.toCore ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.ModuleInstSim (TrapStart.prepared ({} : Store H) n).module c.frame.module ∧
      d.frame.module = c.frame.module ∧
      Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec core c := Proofs.core_instantiation hl hc n

theorem module_square (n : Nat) : (TrapStart.sourceModule n).toLime.toCore =
    (TrapStart.sourceModule n).toCore := Module.toLime_toCore _

theorem nohost_lime {H : Type} : Runtime.HostSemantics.Compatible Func.toLime
    (noHostCalls : HostSemantics H) (noHostCalls : Silmaril.Wasm.Lime1.Execution.HostSemantics H) := Proofs.nohost_lime

theorem nohost_core {H : Type} (core : Silmaril.Wasm.Execution.Core.HostSemantics H) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible
      (noHostCalls : Silmaril.Wasm.Lime1.Execution.HostSemantics H) core := Proofs.nohost_core core
end Silmaril.Wasm.V1.SOS.Transport
