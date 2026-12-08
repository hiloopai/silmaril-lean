module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallNative
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Proofs
open Silmaril.Wasm.Execution.Runtime

theorem allocated_wf (n : Nat) : Silmaril.Wasm.Lime1.Execution.StoreWF ((CallSequence.prepared n).store.mapCode V1.Func.toLime) := by
  constructor
  · intro i t m c hf
    rcases i with _ | (_ | i) <;>
      simp_all [CallSequence.prepared, HostTransport.nativeStore,
        Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode,
        Silmaril.Wasm.Lime1.Execution.ModWF, CallerStart.instanceFor]
    rcases hf with ⟨rfl, rfl, rfl⟩
    simp
  · simp [CallSequence.prepared, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

theorem initial_core_related (n : Nat) :
    Transport.CoreRelated (NoStart.initial (CallSequence.prepared n)) (CallSequence.invocation n) := by
  refine ⟨rfl, allocated_wf n, ?_, ?_⟩
  · change Silmaril.Wasm.Lime1.Execution.ModWF ((CallSequence.prepared n).store.mapCode V1.Func.toLime) (CallSequence.prepared n).module
    simp [Silmaril.Wasm.Lime1.Execution.ModWF, CallSequence.prepared, CallerStart.prepared,
      CallerStart.instanceFor, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
  · change 1 < 2 ∧ True
    decide

theorem transported_steps {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit} {n : Nat} {c : V1.Execution.Config Unit}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hs : V1.Execution.Steps src (NoStart.initial (CallSequence.prepared n)) c) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] (CallSequence.entry n) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSequence.entry n) d ∧ Transport.CoreRelated c d := by
  obtain ⟨d, hd, hr⟩ := Transport.steps_core hl hc hs (initial_core_related n)
  have hp : Silmaril.Wasm.Execution.Core.Steps .spec host (CallSequence.entry n) (CallSequence.invocation n) :=
    (CallSequence.entry_steps_iff n (CallSequence.invocation n)).mpr (.inr (.inl rfl))
  exact ⟨d, CallSequence.exists_entry n host, hp.trans hd, hr⟩

theorem transported_history {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit} {n k : Nat} {p : Values} {s : NativeStore}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hlookup : Lookup src n) (hh : History src n k p s) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] (CallSequence.entry n) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSequence.entry n) d ∧ Transport.CoreRelated (body k p s) d := by
  exact transported_steps hl hc (history_reached hlookup hh)
end Silmaril.Wasm.V1.SOS.CallNative.Proofs
