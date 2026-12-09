module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleBridge
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleModel
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
open Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.Lime1.Execution.ToCore

theorem bump_wf (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (bump b s) := h

theorem bump_frontier (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (bump b s) := Silmaril.ListExt.refl _ _

theorem erase_bump (b : Bool) (s : Silmaril.Wasm.Execution.Core.Store Bool) :
    Store.erase (CallSchedule.bump b s) = CallSchedule.bump b (Store.erase s) := by
  simp only [Store.erase, CallSchedule.bump, List.map_append, List.map_cons, List.map_nil]
  cases b <;> rfl

theorem bump_square (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) :
    (bump b s).toCore = CallSchedule.bump b s.toCore := by
  simp only [bump, Silmaril.Wasm.Execution.Runtime.Store.toCore, CallSchedule.bump, List.map_append, List.map_cons, List.map_nil]
  cases b <;> rfl

theorem related_length {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Bool}
    (h : StoreRel ns cs) : cs.globals.length = ns.globals.length := by
  have hh := congrArg (fun s : Silmaril.Wasm.Execution.Core.Store Bool => s.globals.length) h
  simpa only [Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, Silmaril.Wasm.Execution.Runtime.Store.mapCode, List.length_map] using hh

theorem related_bump (b : Bool) {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Bool}
    (h : StoreRel ns cs) : StoreRel (bump b ns) (CallSchedule.bump b cs) := by
  change Store.erase (CallSchedule.bump b cs) = ((bump b ns).mapCode V1.Func.toLime).toCore
  rw [erase_bump, h]
  simpa only [bump, Silmaril.Wasm.Execution.Runtime.Store.mapCode] using (bump_square b (ns.mapCode V1.Func.toLime)).symm

theorem runtime_compatible (reply : Bool → Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) := by
  intro h s args out ho
  rcases ho with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem core_compatible (reply : Bool → Nat → NativeResult) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (coreHost reply) := by
  constructor
  · intro h s args t r ho hwf
    rcases ho with ⟨_, he⟩
    cases he
    exact ⟨bump_wf h s hwf, bump_frontier h s⟩
  · intro h s args out sc ho hs
    rcases ho with ⟨rfl, rfl⟩
    have hlen : sc.globals.length = s.globals.length := by
      have hh := congrArg (fun t : Silmaril.Wasm.Execution.Core.Store Bool => t.globals.length) hs
      simpa only [Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, List.length_map] using hh
    refine ⟨.returned (CallSchedule.bump h sc) (reply h s.globals.length).toCore, ?_, ?_, rfl⟩
    · exact ⟨rfl, by rw [← hlen]; rfl⟩
    · change Store.erase (CallSchedule.bump h sc) = (bump h s).toCore
      rw [erase_bump, hs, bump_square]

theorem runtime_reply_lift (reply : Bool → Nat → NativeResult) (schedule : List Bool) :
    ReplyLift (runtimeHost reply) (coreReplies reply) schedule := by
  intro b remaining p cs hc ns hn hrel r ct hr
  rcases hr with ⟨rfl, rfl⟩
  refine ⟨bump b ns, ?_, related_bump b hrel⟩
  exact ⟨rfl, congrArg (Silmaril.Wasm.Execution.Host.Outcome.returned (bump b ns))
    (congrArg (reply b) (related_length hrel))⟩

theorem runtime_projected_iff (reply : Bool → Nat → NativeResult) (schedule : List Bool)
    (P : Silmaril.Wasm.Execution.Core.Store Bool → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation (runtimeHost reply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSchedule.Outcome (coreReplies reply) schedule ct r ∧ CallerStart.VoidResult r ∧
      P (Store.erase ct) :=
  projected_instantiation_iff (CallSchedule.updating_adequate (coreReply reply) schedule)
    (CallSchedule.updating_lookup (coreReply reply) schedule) (runtime_reply_lift reply schedule)
    (runtime_lookup reply schedule) (runtime_compatible reply) (core_compatible reply) P r
end Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
