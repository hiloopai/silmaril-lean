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

 theorem divergence {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core)
    {a : Config H} {c : Silmaril.Wasm.Execution.Core.Config H}
    (h : Diverges src a) (hs : CoreRelated a c) :
    Silmaril.Wasm.Lime1.Execution.Diverges lime a.toLime ∧
      Silmaril.Wasm.Execution.Core.Diverges .spec core c :=
  ⟨h.toLime hl, (h.toLime hl).toCore hc hs⟩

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
    TrapStart.instanceFor, Config.toLime, Store.mapCode, FuncInst.mapCode, AdminInstr.map]
  intro i t m c hf
  cases i with
  | zero => simp at hf; obtain ⟨rfl, rfl, rfl⟩ := hf; simp
  | succ i => simp at hf

 theorem empty_bounds {H : Type} (n : Nat) :
    Silmaril.Wasm.Lime1.Execution.InstantiationBounds ({} : Silmaril.Wasm.Lime1.Execution.Store H)
      (TrapStart.sourceModule n).toLime := by
  constructor <;> simp [Silmaril.Wasm.Lime1.Execution.StoreWF, TrapStart.sourceModule,
    Module.toLime]

 theorem core_trace {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    ∃ d, Silmaril.Wasm.Execution.Core.Steps .spec core (initial ({} : Store H) n).toLime.toCore d ∧
      CoreRelated (final ({} : Store H) n) d ∧ d.code = [.trap] := by
  obtain ⟨d, hd, hs⟩ := (lime_trace hl {} n).toCore hc
    (Silmaril.Wasm.Lime1.Execution.Sim.refl_toCore _ (empty_wf n))
  exact ⟨d, hd, hs, hs.result (r := .trap) rfl⟩

 theorem core_trap {H : Type} {src : HostSemantics H} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics H}
    {core : Silmaril.Wasm.Execution.Core.HostSemantics H}
    (hl : Runtime.HostSemantics.Compatible Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime core) (n : Nat) :
    Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec core
      (initial ({} : Store H) n).toLime.toCore := by
  obtain ⟨d, hd, _, hr⟩ := core_trace hl hc n
  exact .inl ⟨d, .trap, hd, hr, rfl⟩

 theorem core_residual {H : Type} {s : Store H} {n : Nat}
    {d : Silmaril.Wasm.Execution.Core.Config H} (hs : CoreRelated (final s n) d) :
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (final s n).toLime.store.toCore ∧
    Silmaril.Wasm.Lime1.Execution.ToCore.Frame.erase d.frame = (final s n).toLime.frame.toCore ∧
    d.code = [.trap] := by
  have hn := Silmaril.Wasm.Lime1.Execution.ToCore.Config.norm_eq_toCore_iff.mp hs.1
  exact ⟨hn.1, hn.2.1, hs.result (r := .trap) rfl⟩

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
      Behaviour.traps ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec core c := by
  have hi : Silmaril.Wasm.Lime1.Execution.Instantiation lime {}
      (TrapStart.sourceModule n).toLime []
      ((TrapStart.prepared ({} : Store H) n).store.mapCode Func.toLime)
      (TrapStart.prepared ({} : Store H) n).module .trap := by
    simpa [Store.mapCode] using lime_instantiation hl ({} : Store H) n
  obtain ⟨c, d, hi, hr, ho, hs, hm, hf⟩ := hi.toCore hc (empty_bounds n)
  exact ⟨c, d, hi, hr, ho, hs, hm, hf, .inl ⟨d, .trap, hr, ho, rfl⟩⟩

 theorem nohost_lime {H : Type} : Runtime.HostSemantics.Compatible Func.toLime
    (noHostCalls : HostSemantics H) (noHostCalls : Silmaril.Wasm.Lime1.Execution.HostSemantics H) :=
  fun _ _ _ _ h => h.elim

 theorem nohost_core {H : Type} (core : Silmaril.Wasm.Execution.Core.HostSemantics H) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible
      (noHostCalls : Silmaril.Wasm.Lime1.Execution.HostSemantics H) core :=
  ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
end Silmaril.Wasm.V1.SOS.Transport.Proofs
