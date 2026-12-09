module
public import Silmaril.Wasm.V1.SOS.NativeDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeDivergence.Proofs
open CallNative Silmaril.Wasm.Execution.Runtime

theorem runtime_history_erase (reply : Nat → NativeResult) (D : Nat → Prop) {n k : Nat} {p : Values} {s : NativeStore}
    (hp : History (runtimeHost reply D) n k p s) : History (CallNative.runtimeHost reply) n k p s := by
  induction hp with
  | initial => exact .initial
  | values _ hh ih =>
    rcases hh with hh | ⟨_, he, _⟩
    · exact .values ih hh
    · cases he

theorem runtime_history_include (reply : Nat → NativeResult) (D : Nat → Prop) {n k : Nat} {p : Values} {s : NativeStore}
    (hp : History (CallNative.runtimeHost reply) n k p s) : History (runtimeHost reply D) n k p s := by
  induction hp with
  | initial => exact .initial
  | values _ hh ih => exact .values ih (.inl hh)

theorem runtime_lookup (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) : Lookup (runtimeHost reply D) n := by
  intro k p s hp
  exact CallNative.runtime_lookup reply n k p s (runtime_history_erase reply D hp)

theorem runtime_reply_lift (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    ReplyLift (runtimeHost reply D) (CallNative.coreReplies reply) n := by
  intro k p cs hp ns hn hrel r ct hr
  obtain ⟨nt, hh, ht⟩ := CallNative.runtime_reply_lift reply n k p cs hp ns (runtime_history_erase reply D hn) hrel r ct hr
  exact ⟨nt, .inl hh, ht⟩

theorem runtime_D_lift (reply : Nat → NativeResult) (D : Nat → Prop) (n : Nat) :
    DLift (runtimeHost reply D) (CallNative.coreReplies reply) (fun s => D s.globals.length) n := by
  intro k p cs hp ns hn hrel hD
  exact .inr ⟨rfl, rfl, by simpa only [CallNative.related_length hrel] using hD⟩

theorem runtime_compatible (reply : Nat → NativeResult) (D : Nat → Prop) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply D) (runtimeHost reply D) := by
  intro h s args out ho
  rcases ho with ho | ho
  · exact .inl (CallNative.runtime_compatible reply h s args out ho)
  · rcases ho with ⟨ha, rfl, hD⟩
    exact .inr ⟨ha, rfl, hD⟩

theorem core_compatible (reply : Nat → NativeResult) (D : Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply D) (coreHost reply D) := by
  constructor
  · intro h s args t r ho hwf
    rcases ho with ⟨_, he⟩ | ⟨_, he, _⟩
    · cases he; exact ⟨CallNative.bump_wf s hwf, CallNative.bump_frontier s⟩
    · cases he
  · intro h s args out sc ho hs
    have hlen : sc.globals.length = s.globals.length := by
      have hh := congrArg (fun t : Silmaril.Wasm.Execution.Core.Store Unit => t.globals.length) hs
      simpa only [Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, List.length_map] using hh
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hD⟩
    · refine ⟨.returned (CallSequence.bump sc) (reply s.globals.length).toCore, .inl ?_, ?_, rfl⟩
      · exact ⟨rfl, by rw [← hlen]⟩
      · change Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (CallSequence.bump sc) = (CallNative.bump s).toCore
        rw [CallNative.erase_bump, hs, CallNative.bump_square]
    · exact ⟨.diverged, .inr ⟨rfl, rfl, by simpa only [hlen] using hD⟩, trivial⟩
end Silmaril.Wasm.V1.SOS.NativeDivergence.Proofs
