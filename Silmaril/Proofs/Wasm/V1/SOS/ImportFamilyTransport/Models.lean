module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Lift
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Bridge
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
open Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.Lime1.Execution.ToCore
open ImportFamily ImportFamilyFinite
variable {k : Nat}

theorem bump_wf (i : Fin k) (s : Silmaril.Wasm.Lime1.Execution.Store (Fin k)) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (nativeBump i s) := h

theorem bump_frontier (i : Fin k) (s : Silmaril.Wasm.Lime1.Execution.Store (Fin k)) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (nativeBump i s) := Silmaril.ListExt.refl _ _

theorem erase_bump (i : Fin k) (s : Silmaril.Wasm.Execution.Core.Store (Fin k)) :
    Store.erase (bump i s) = bump i (Store.erase s) := by
  simp only [Store.erase, bump, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem bump_square (i : Fin k) (s : Silmaril.Wasm.Lime1.Execution.Store (Fin k)) :
    (nativeBump i s).toCore = bump i s.toCore := by
  simp only [nativeBump, Silmaril.Wasm.Execution.Runtime.Store.toCore, bump, List.map_append, List.map_cons, List.map_nil]

theorem related_length {ns : NativeStore k} {cs : Silmaril.Wasm.Execution.Core.Store (Fin k)}
    (h : StoreRel ns cs) : cs.globals.length = ns.globals.length := by
  have hh := congrArg (fun s : Silmaril.Wasm.Execution.Core.Store (Fin k) => s.globals.length) h
  simpa only [Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, Silmaril.Wasm.Execution.Runtime.Store.mapCode, List.length_map] using hh

theorem related_bump (i : Fin k) {ns : NativeStore k} {cs : Silmaril.Wasm.Execution.Core.Store (Fin k)}
    (h : StoreRel ns cs) : StoreRel (nativeBump i ns) (bump i cs) := by
  change Store.erase (bump i cs) = ((nativeBump i ns).mapCode V1.Func.toLime).toCore
  rw [erase_bump, h]
  simpa only [nativeBump, Silmaril.Wasm.Execution.Runtime.Store.mapCode] using (bump_square i (ns.mapCode V1.Func.toLime)).symm

theorem runtime_compatible (reply : Fin k → Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) := by
  intro i s args out ho
  rcases ho with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem core_compatible (reply : Fin k → Nat → NativeResult) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (updatingHost reply) := by
  constructor
  · intro i s args t r ho hwf
    rcases ho with ⟨_, he⟩
    cases he
    exact ⟨bump_wf i s hwf, bump_frontier i s⟩
  · intro i s args out sc ho hs
    rcases ho with ⟨rfl, rfl⟩
    have hlen : sc.globals.length = s.globals.length := by
      have hh := congrArg (fun t : Silmaril.Wasm.Execution.Core.Store (Fin k) => t.globals.length) hs
      simpa only [Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, List.length_map] using hh
    refine ⟨.returned (bump i sc) (reply i s.globals.length).toCore, ?_, ?_, rfl⟩
    · exact ⟨rfl, by rw [← hlen]⟩
    · change Store.erase (bump i sc) = (nativeBump i s).toCore
      rw [erase_bump, hs, bump_square]

theorem runtime_reply_lift (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ReplyLift (runtimeHost reply) (updatingReplies reply) hk schedule := by
  intro i remaining p cs hc ns hn hrel r ct hr
  rcases hr with ⟨rfl, rfl⟩
  refine ⟨nativeBump i ns, ?_, related_bump i hrel⟩
  exact ⟨rfl, congrArg (Silmaril.Wasm.Execution.Host.Outcome.returned (nativeBump i ns))
    (congrArg (reply i) (related_length hrel))⟩

theorem runtime_projected_iff (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k))
    (P : Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation (runtimeHost reply) (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome (updatingReplies reply) schedule (store hk schedule) ct r ∧ CallerStart.VoidResult r ∧ P (Store.erase ct) :=
  projected_instantiation_iff (updating_adequate reply hk schedule) (updating_lookup reply hk schedule)
    (runtime_reply_lift reply hk schedule) (runtime_lookup reply hk schedule) (runtime_compatible reply) (core_compatible reply) P r
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
