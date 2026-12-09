module
public import Silmaril.Wasm.V1.SOS.CallerTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallerTransport

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerTransport
open Silmaril.Wasm.Execution.Core
open HostTransport (NativeResult runtimeHost coreHost)

theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds HostTransport.limeStore CallerStart.sourceModule.toLime :=
  Proofs.bounds

theorem allocation : allocModule? HostTransport.coreStore source [.func 0] [] [] [] = some (store, frame.module) :=
  Proofs.allocation

theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host HostTransport.coreStore source [.func 0] entry :=
  Proofs.exists_entry host

theorem instantiate_inv {host : HostSemantics Unit} {c : Config Unit}
    (h : Instantiate .spec host HostTransport.coreStore source [.func 0] c) : c = entry := Proofs.instantiate_inv h

/-- The actual host is reached at the allocated TWO-function store. -/
theorem host_step_iff (R : NativeResult → Prop) (D : Prop) (d : Config Unit) :
    Step .spec (coreHost R D) (config .host) d ↔
      (∃ r, R r ∧ d = config (.label r)) ∨ (D ∧ d = config .host) := Proofs.host_step_iff R D d

/-- Every frame step inverted: raw nonempty values CANNOT escape an arity-zero frame. -/
theorem frame_step_iff {host : HostSemantics Unit} (r : NativeResult) (d : Config Unit) :
    Step .spec host (config (.frame r)) d ↔ CallerStart.VoidResult r ∧ d = config (.done r) :=
  Proofs.frame_step_iff r d

theorem reachable (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (h : Steps .spec (coreHost R D) entry c) : ∃ p, c = config p ∧ Admitted R p := Proofs.reachable R D h

/-- All actual transitions descend in rank when explicit host divergence is absent. -/
theorem no_divergence_of_not (R : NativeResult → Prop) (D : Prop) (hn : ¬ D) (p : Phase) :
    ¬ Diverges .spec (coreHost R D) (config p) := Proofs.no_divergence_of_not R D hn p

/-- Actual trace to the raw returned frame, including unsupported replies. -/
theorem raw_trace (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r) :
    Steps .spec (coreHost R D) entry (config (.frame r)) := Proofs.raw_trace R D r hr

theorem result_iff (R : NativeResult → Prop) (D : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d res) ↔
      ∃ r, R r ∧ CallerStart.VoidResult r ∧ res = r.toCore := Proofs.result_iff R D res

theorem divergence_iff (R : NativeResult → Prop) (D : Prop) : Diverges .spec (coreHost R D) entry ↔ D :=
  Proofs.divergence_iff R D

theorem behaviour_iff (R : NativeResult → Prop) (D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost R D) entry ↔
      (∃ r, R r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) :=
  Proofs.behaviour_iff R D b

/-- Complete public observation-set classification for EVERY actual admitted Core entry. -/
theorem instantiated_behaviours (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (h : Instantiate .spec (coreHost R D) HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec (coreHost R D) c =
      {b | (∃ r, R r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D)} :=
  Proofs.instantiated_behaviours R D h

theorem transported_return (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r)
    (hv : CallerStart.VoidResult r) :
    ∃ c d, Instantiate .spec (coreHost R D) HostTransport.coreStore source [.func 0] c ∧
      Entry.Finishes .spec (coreHost R D) c d r.toCore ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = store := Proofs.transported_return R D r hr hv

theorem transported_divergence (R : NativeResult → Prop) (D : Prop) (hd : D) :
    ∃ c, Instantiate .spec (coreHost R D) HostTransport.coreStore source [.func 0] c ∧
      Diverges .spec (coreHost R D) c := Proofs.transported_divergence R D hd

/-- Genuine native finite-result reflection, without silently imposing a global void-reply contract. -/
theorem native_result_iff (R : NativeResult → Prop) (D : Prop) (r : NativeResult) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d r.toCore) ↔
      V1.Execution.Instantiation (runtimeHost R D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        prepared.store (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r := Proofs.native_result_iff R D r

theorem native_divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) entry ↔
      V1.Execution.InstantiationDiverges (runtimeHost R D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩] :=
  Proofs.native_divergence_iff R D

theorem frame_terminal_iff (R : NativeResult → Prop) (D : Prop) (r : NativeResult) :
    (∀ d, ¬ Step .spec (coreHost R D) (config (.frame r)) d) ↔ ¬ CallerStart.VoidResult r :=
  Proofs.frame_terminal_iff R D r

theorem host_blocked_iff (R : NativeResult → Prop) (D : Prop) :
    (∀ d, ¬ Step .spec (coreHost R D) (config .host) d) ↔ (∀ r, ¬ R r) ∧ ¬ D := Proofs.host_blocked_iff R D

theorem returns_void_iff (R : NativeResult → Prop) (D : Prop) :
    CallerStart.ReturnsVoid (runtimeHost R D) () prepared.store ↔ ∀ r, R r → CallerStart.VoidResult r :=
  Proofs.returns_void_iff R D

/-- The exact minimal reply-typing contract to exclude RETURN-INDUCED frame blocks. -/
theorem no_frame_blocks_iff (R : NativeResult → Prop) (D : Prop) :
    (∀ r, R r → ∃ d, Step .spec (coreHost R D) (config (.frame r)) d) ↔
      ∀ r, R r → CallerStart.VoidResult r := Proofs.no_frame_blocks_iff R D

theorem behaviour_iff_of_void (R : NativeResult → Prop) (D : Prop)
    (hv : ∀ r, R r → CallerStart.VoidResult r) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost R D) entry ↔
      (∃ r, R r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := Proofs.behaviour_iff_of_void R D hv b

/-- Exhaustive terminal classification: absent reply, unsupported returned arity, completed result. -/
theorem terminal_cases (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (hr : Steps .spec (coreHost R D) entry c)
    (ht : ∀ d, ¬ Step .spec (coreHost R D) c d) :
    (c = config .host ∧ (∀ r, ¬ R r) ∧ ¬ D) ∨
    (∃ r, R r ∧ ¬ CallerStart.VoidResult r ∧ c = config (.frame r)) ∨
    (∃ r, R r ∧ CallerStart.VoidResult r ∧ c = config (.done r)) := Proofs.terminal_cases R D hr ht
/-- Pre-reply resolution is independent of the future host policy. -/
theorem start_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host entry d) : d = config .invoke := Proofs.start_successor h

theorem invoke_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .invoke) d) : d = config .call := Proofs.invoke_successor h

theorem call_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .call) d) : d = config .host := Proofs.call_successor h

/-- Invert the actual caller contexts without constraining a returned store. -/
theorem host_context_inv {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .host) d) :
    ∃ s' f' code, Step .spec host (HostTransport.callout store frame) ⟨s', f', code⟩ ∧
      d = ⟨s', frame, [.frame 0 f' [.label 0 [] code]]⟩ := Proofs.running_inv true h

/-- Result LABEL exit inversion is independent of store and host. -/
theorem label_result_exit {r : NativeResult} {out : List Admin}
    (h : LabelExit 0 [] r.toCore.toAdmin out) : out = r.toCore.toAdmin := Proofs.label_result_exit h

/-- Result FRAME exit inversion holds at arbitrary actual stores/frames. -/
theorem frame_result_exit {s : Store Unit} {f : Frame} {r : NativeResult} {out : List Admin}
    (h : FrameExit s f 0 r.toCore.toAdmin out) : out = r.toCore.toAdmin ∧ CallerStart.VoidResult r :=
  Proofs.frame_result_exit h
theorem frame_result_exit_generic {H : Type} {s : Store H} {f : Frame} {r : NativeResult} {out : List Admin}
    (h : FrameExit s f 0 r.toCore.toAdmin out) : out = r.toCore.toAdmin ∧ CallerStart.VoidResult r :=
  Proofs.frame_result_exit_generic h
end Silmaril.Wasm.V1.SOS.CallerTransport
