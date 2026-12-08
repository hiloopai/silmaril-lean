module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeSchedule
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
open Silmaril.Wasm.Execution.Runtime

theorem allocated_wf (schedule : List Bool) :
    Silmaril.Wasm.Lime1.Execution.StoreWF ((CallSchedule.prepared schedule).store.mapCode V1.Func.toLime) := by
  constructor
  · intro i t m c hf
    rcases i with _ | (_ | (_ | i)) <;>
      simp_all [CallSchedule.prepared, CallSchedule.input, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
        Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode, Silmaril.Wasm.Lime1.Execution.ModWF, CallSchedule.moduleInstance]
    rcases hf with ⟨rfl, rfl, rfl⟩
    simp
  · simp [CallSchedule.prepared, CallSchedule.input, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

theorem initial_core_related (schedule : List Bool) :
    Transport.CoreRelated (NoStart.initial (CallSchedule.prepared schedule)) (CallSchedule.invocation schedule) := by
  refine ⟨rfl, allocated_wf schedule, ?_, ?_⟩
  · change Silmaril.Wasm.Lime1.Execution.ModWF ((CallSchedule.prepared schedule).store.mapCode V1.Func.toLime) (CallSchedule.prepared schedule).module
    simp [Silmaril.Wasm.Lime1.Execution.ModWF, CallSchedule.prepared, CallSchedule.moduleInstance,
      CallSchedule.input, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
  · change 2 < 3 ∧ True
    decide

theorem transported_steps {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool} {schedule : List Bool} {c : V1.Execution.Config Bool}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hs : V1.Execution.Steps src (NoStart.initial (CallSchedule.prepared schedule)) c) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] (CallSchedule.entry schedule) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSchedule.entry schedule) d ∧ Transport.CoreRelated c d := by
  obtain ⟨d, hd, hr⟩ := Transport.steps_core hl hc hs (initial_core_related schedule)
  have hp : Silmaril.Wasm.Execution.Core.Steps .spec host (CallSchedule.entry schedule) (CallSchedule.invocation schedule) :=
    Relation.ReflTransGen.single (CallSchedule.start_step schedule host)
  exact ⟨d, CallSchedule.exists_entry schedule host, hp.trans hd, hr⟩

theorem transported_history {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool} {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hlookup : Lookup src schedule) (hh : History src schedule remaining p s) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] (CallSchedule.entry schedule) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSchedule.entry schedule) d ∧ Transport.CoreRelated (body remaining p s) d :=
  transported_steps hl hc (history_reached hlookup hh)
end Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
