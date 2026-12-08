module

public import Silmaril.Wasm.V1.SOS.Transport.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Transport.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

 theorem step_lime {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) {a b : Config H}
    (h : Step src a b) : Silmaril.Wasm.Lime1.Execution.Step lime a.toLime b.toLime := h.toLime hosts

 theorem steps_lime {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) {a b : Config H}
    (h : Steps src a b) : Silmaril.Wasm.Lime1.Execution.Steps lime a.toLime b.toLime := h.toLime hosts

 theorem step_core {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core)
    {a b : Config H} {c : Silmaril.Wasm.Execution.Core.Config H}
    (h : Step src a b) (hs : CoreRelated a c) :
    ∃ d, Relation.TransGen (Silmaril.Wasm.Execution.Core.Step .spec core) c d ∧ CoreRelated b d :=
  (h.toLime hl).toCore hc hs

 theorem steps_core {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core)
    {a b : Config H} {c : Silmaril.Wasm.Execution.Core.Config H}
    (h : Steps src a b) (hs : CoreRelated a c) :
    ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec core c d ∧ CoreRelated b d :=
  (h.toLime hl).toCore hc hs

 theorem lime_trace {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) (s : Store H) (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.Steps lime (initial s n).toLime (final s n).toLime :=
  ((TrapStart.trace src s n).erase).toLime hosts

 theorem lime_instantiation {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    (hosts : Runtime.HostSemantics.Compatible Func.toLime src lime) (s : Store H) (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.Instantiation lime (s.mapCode Func.toLime)
      (TrapStart.sourceModule n).toLime [] ((TrapStart.prepared s n).store.mapCode Func.toLime)
      (TrapStart.prepared s n).module .trap := by
  have hi := (TrapStart.instantiation_iff src s n _ _ .trap).mpr ⟨rfl, rfl, rfl⟩
  exact hi.toLime hosts

 theorem source_trap {H : Type} (src : HostSemantics H) (s : Store H) (n : Nat) :
    Behaviour.traps ∈ behavioursOf src (initial s n) := by
  exact .inl ⟨final s n, .trap, (TrapStart.trace src s n).erase, rfl, rfl⟩

 theorem empty_wf {H : Type} (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.ConfigWF (initial ({} : Store H) n).toLime := by
  simp [Silmaril.Wasm.Lime1.Execution.ConfigWF, Silmaril.Wasm.Lime1.Execution.StoreWF,
    Silmaril.Wasm.Lime1.Execution.ModWF, Silmaril.Wasm.Lime1.Execution.Admin.listWF,
    Silmaril.Wasm.Lime1.Execution.Admin.WF, initial, NoStart.initial, TrapStart.prepared,
    TrapStart.instanceFor, Config.toLime, Store.mapCode, FuncInst.mapCode]

 theorem empty_bounds {H : Type} (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.InstantiationBounds ({} : Silmaril.Wasm.Lime1.Execution.Store H)
      (TrapStart.sourceModule n).toLime := by
  constructor <;> simp [Silmaril.Wasm.Lime1.Execution.StoreWF, TrapStart.sourceModule,
    Module.toLime, Silmaril.Wasm.Lime1.Module.elems, Silmaril.Wasm.Lime1.Module.data]

 theorem core_trace {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec core (initial ({} : Store H) n).toLime.toCore d ∧
      CoreRelated (final ({} : Store H) n) d ∧ d.code = [.trap] := by
  obtain ⟨d, hd, hs⟩ := (lime_trace hl {} n).toCore hc
    (Silmaril.Wasm.Lime1.Execution.Sim.refl_toCore _ (empty_wf n))
  exact ⟨d, hd, hs, hs.result rfl⟩

 theorem core_trap {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec core
      (initial ({} : Store H) n).toLime.toCore := by
  obtain ⟨d, hd, _, hr⟩ := core_trace hl hc n
  exact .inl ⟨d, .trap, hd, hr, rfl⟩
end Silmaril.Wasm.V1.SOS.Transport.Proofs
