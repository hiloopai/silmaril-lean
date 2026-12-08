module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeBridge
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Proofs
open Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.Lime1.Execution.ToCore

theorem bump_wf (s : Silmaril.Wasm.Lime1.Execution.Store Unit) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (bump s) := h

theorem bump_frontier (s : Silmaril.Wasm.Lime1.Execution.Store Unit) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (bump s) := Silmaril.ListExt.refl _ _

theorem erase_bump (s : Silmaril.Wasm.Execution.Core.Store Unit) :
    Store.erase (CallSequence.bump s) = CallSequence.bump (Store.erase s) := by
  simp only [Store.erase, CallSequence.bump, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem bump_square (s : Silmaril.Wasm.Lime1.Execution.Store Unit) :
    (bump s).toCore = CallSequence.bump s.toCore := by
  simp only [bump, Silmaril.Wasm.Execution.Runtime.Store.toCore, CallSequence.bump, List.map_append, List.map_cons, List.map_nil]

theorem related_length {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Unit}
    (h : CallerPolicy.StoreRel ns cs) : cs.globals.length = ns.globals.length := by
  have hh := congrArg (fun s : Silmaril.Wasm.Execution.Core.Store Unit => s.globals.length) h
  simpa only [Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, Silmaril.Wasm.Execution.Runtime.Store.mapCode, List.length_map] using hh

theorem related_bump {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Unit}
    (h : CallerPolicy.StoreRel ns cs) : CallerPolicy.StoreRel (bump ns) (CallSequence.bump cs) := by
  change Store.erase (CallSequence.bump cs) = ((bump ns).mapCode V1.Func.toLime).toCore
  rw [erase_bump, h]
  simpa only [bump, Silmaril.Wasm.Execution.Runtime.Store.mapCode] using (bump_square (ns.mapCode V1.Func.toLime)).symm

theorem runtime_compatible (reply : Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) := by
  intro h s args out ho
  rcases ho with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem core_compatible (reply : Nat → NativeResult) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (coreHost reply) := by
  constructor
  · intro h s args t r ho hwf
    rcases ho with ⟨_, he⟩
    cases he
    exact ⟨bump_wf s hwf, bump_frontier s⟩
  · intro h s args out sc ho hs
    rcases ho with ⟨rfl, rfl⟩
    have hlen : sc.globals.length = s.globals.length := by
      have hh := congrArg (fun t : Silmaril.Wasm.Execution.Core.Store Unit => t.globals.length) hs
      simpa only [Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, List.length_map] using hh
    refine ⟨.returned (CallSequence.bump sc) (reply s.globals.length).toCore, ?_, ?_, rfl⟩
    · exact ⟨rfl, by rw [← hlen]⟩
    · change Store.erase (CallSequence.bump sc) = (bump s).toCore
      rw [erase_bump, hs, bump_square]

theorem runtime_history_funcs (reply : Nat → NativeResult) {n k : Nat} {p : Values} {s : NativeStore}
    (hp : History (runtimeHost reply) n k p s) : s.funcs = (CallSequence.prepared n).store.funcs := by
  induction hp with
  | initial => rfl
  | values _ hh ih =>
    rcases hh with ⟨_, he⟩
    have ht := (Silmaril.Wasm.Execution.Host.Outcome.returned.inj he).1
    rw [ht]
    exact ih

theorem runtime_lookup (reply : Nat → NativeResult) (n : Nat) : Lookup (runtimeHost reply) n := by
  intro k p s hp
  rw [runtime_history_funcs reply hp]
  rfl

theorem runtime_reply_lift (reply : Nat → NativeResult) (n : Nat) :
    ReplyLift (runtimeHost reply) (coreReplies reply) n := by
  intro k p cs hc ns hn hrel r ct hr
  rcases hr with ⟨rfl, rfl⟩
  refine ⟨bump ns, ?_, related_bump hrel⟩
  exact ⟨rfl, congrArg (Silmaril.Wasm.Execution.Host.Outcome.returned (bump ns)) (congrArg reply (related_length hrel))⟩
end Silmaril.Wasm.V1.SOS.CallNative.Proofs
