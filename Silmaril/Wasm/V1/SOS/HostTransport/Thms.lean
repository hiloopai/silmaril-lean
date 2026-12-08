module
public import Silmaril.Wasm.V1.SOS.HostTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.HostTransport

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostTransport
open Silmaril.Wasm.Execution.Core

/-- Exact pointwise returned-outcome adequacy, strictly stronger than forward compatibility. -/
theorem core_return_iff (R : NativeResult → Prop) (D : Prop) (s after : Store Unit)
    (args : List Val) (r : Result) : coreHost R D () s args (.returned after r) ↔
      args = [] ∧ after = s ∧ ∃ q, R q ∧ r = q.toCore := Iff.rfl

theorem core_diverged_iff (R : NativeResult → Prop) (D : Prop) (s : Store Unit) (args : List Val) :
    coreHost R D () s args .diverged ↔ args = [] ∧ D := Iff.rfl

theorem lime_compatible (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost R D) (runtimeHost R D) := Proofs.lime_compatible R D

theorem core_compatible (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost R D) (coreHost R D) := Proofs.core_compatible R D

theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds limeStore HostStart.sourceModule.toLime :=
  Proofs.bounds

theorem allocation : allocModule? coreStore source [.func 0] [] [] [] = some (coreStore, frame.module) :=
  Proofs.allocation

/-- Admission is independent of whether this host ever responds. -/
theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host coreStore source [.func 0] entry :=
  Proofs.exists_entry host

theorem instantiate_inv {host : HostSemantics Unit} {c : Config Unit}
    (h : Instantiate .spec host coreStore source [.func 0] c) : c = entry := Proofs.instantiate_inv h

/-- Local callout inversion also applies at a defined caller's allocated store. -/
theorem callout_step_iff (R : NativeResult → Prop) (D : Prop) (s : Store Unit) (f : Frame)
    (hf : s.funcs[0]? = some hostFunction) (d : Config Unit) :
    Step .spec (coreHost R D) (callout s f) d ↔
      (∃ r, R r ∧ d = resultAt s f r.toCore) ∨ (D ∧ d = callout s f) := Proofs.callout_step_iff R D s f hf d

theorem result_admin_inj {a b : Result} (h : a.toAdmin = b.toAdmin) : a = b := Proofs.result_admin_inj h

theorem runtime_result_inj : Function.Injective Silmaril.Wasm.Execution.Runtime.Result.toCore :=
  Proofs.runtime_result_inj

/-- Retains real host-divergence self-steps and every admitted raw numeric reply. -/
theorem parked_step_iff (R : NativeResult → Prop) (D : Prop) (d : Config Unit) :
    Step .spec (coreHost R D) parked d ↔
      (∃ r, R r ∧ d = finished r.toCore) ∨ (D ∧ d = parked) := Proofs.parked_step_iff R D d

theorem result_iff (R : NativeResult → Prop) (D : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d res) ↔ ∃ r, R r ∧ res = r.toCore :=
  Proofs.result_iff R D res

theorem divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) entry ↔ D := Proofs.divergence_iff R D

theorem behaviour_iff (R : NativeResult → Prop) (D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost R D) entry ↔
      (∃ r, R r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := Proofs.behaviour_iff R D b

/-- Complete actual public observation classification for every admitted instantiation entry. -/
theorem instantiated_behaviours (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (h : Instantiate .spec (coreHost R D) coreStore source [.func 0] c) :
    behavioursOf .spec (coreHost R D) c =
      {b | (∃ r, R r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D)} :=
  Proofs.instantiated_behaviours R D h

/-- Uses both genuine adapters, not a synthetic comparison execution. -/
theorem transported_return (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r) :
    ∃ c d, Instantiate .spec (coreHost R D) coreStore source [.func 0] c ∧
      Entry.Finishes .spec (coreHost R D) c d r.toCore ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = coreStore := Proofs.transported_return R D r hr

theorem transported_divergence (R : NativeResult → Prop) (D : Prop) (hd : D) :
    ∃ c, Instantiate .spec (coreHost R D) coreStore source [.func 0] c ∧
      Diverges .spec (coreHost R D) c := Proofs.transported_divergence R D hd

theorem native_result_iff (R : NativeResult → Prop) (D : Prop) (r : NativeResult) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d r.toCore) ↔
      V1.Execution.Instantiation (runtimeHost R D) nativeStore HostStart.sourceModule [.func ⟨0⟩]
        nativeStore (HostStart.instanceFor ⟨0⟩) r := Proofs.native_result_iff R D r

theorem native_divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) entry ↔
      V1.Execution.InstantiationDiverges (runtimeHost R D) nativeStore HostStart.sourceModule [.func ⟨0⟩] :=
  Proofs.native_divergence_iff R D

/-- Absent replies are blocked at the parked call, not traps or divergence. -/
theorem blocked_iff (R : NativeResult → Prop) (D : Prop) :
    (∀ d, ¬ Step .spec (coreHost R D) parked d) ↔ (∀ r, ¬ R r) ∧ ¬ D := Proofs.blocked_iff R D
end Silmaril.Wasm.V1.SOS.HostTransport
