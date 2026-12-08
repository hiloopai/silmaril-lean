module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeInstances
import Silmaril.Proofs.Wasm.V1.SOS.CallNative
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeBridge
import Silmaril.Proofs.Wasm.V1.SOS.CallNativeTransport
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

theorem lookup_zero (host : NativeHost) : Lookup host 0 := by
  intro k p s hp
  have hb := segment_remaining_le hp
  omega

theorem zero_instantiation (host : NativeHost) :
    Instantiation host HostTransport.nativeStore (CallSequence.sourceModule 0) [.func ⟨0⟩]
      (CallSequence.prepared 0).store (CallSequence.prepared 0).module (.values []) :=
  instantiate_of_outcome (lookup_zero host) (.values .initial) rfl

theorem count_segment (a k : Nat) (p : Values) (s : NativeStore) :
    Segment (runtimeHost emptyReply) (k+a) p s k p ((bump^[a]) s) := by
  induction a generalizing s with
  | zero => exact .initial
  | succ a ih =>
    have hh : Segment (runtimeHost emptyReply) (k+(a+1)) p s (k+a) p (bump s) := by
      simpa only [List.append_nil, Nat.add_assoc] using
        (Segment.values (host := runtimeHost emptyReply) (q := []) (.initial : Segment (runtimeHost emptyReply) (k+a+1) p s (k+a+1) p s) ⟨rfl, rfl⟩)
    simpa only [Function.iterate_succ_apply] using segment_trans hh (ih (s := bump s))

theorem count_history (n : Nat) : History (runtimeHost emptyReply) n 0 [] ((bump^[n]) (CallSequence.prepared n).store) :=
  by simpa only [Nat.zero_add] using count_segment n 0 [] (CallSequence.prepared n).store

theorem count_instantiation (n : Nat) :
    Instantiation (runtimeHost emptyReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      ((bump^[n]) (CallSequence.prepared n).store) (CallSequence.prepared n).module (.values []) :=
  instantiate_of_outcome (runtime_lookup emptyReply n) (.values (count_history n)) rfl

theorem count_globals (n : Nat) : ((bump^[n]) (CallSequence.prepared n).store).globals = List.replicate n HostMutation.global := by
  have aux : ∀ a (s : NativeStore), ((bump^[a]) s).globals = s.globals ++ List.replicate a HostMutation.global := by
    intro a
    induction a with
    | zero => intro s; simp
    | succ a ih =>
      intro s
      rw [Function.iterate_succ_apply, ih]
      simp [bump, List.append_assoc, List.replicate_succ]
  simpa only [show (CallSequence.prepared n).store.globals = [] from rfl, List.nil_append] using aux n (CallSequence.prepared n).store

theorem three_word_history : History (runtimeHost wordReply) 3 0 [.int .i32 7, .int .i32 8, .int .i32 9]
    (bump (bump (bump (CallSequence.prepared 3).store))) := by
  have h₁ : History (runtimeHost wordReply) 3 2 [.int .i32 7] (bump (CallSequence.prepared 3).store) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (runtimeHost wordReply) 3 1 [.int .i32 7, .int .i32 8] (bump (bump (CallSequence.prepared 3).store)) := .values h₁ ⟨rfl, rfl⟩
  exact .values h₂ ⟨rfl, rfl⟩

theorem three_word_frame : Steps (runtimeHost wordReply) (NoStart.initial (CallSequence.prepared 3))
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult (bump (bump (bump (CallSequence.prepared 3).store)))
      (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) :=
  outcome_frame (runtime_lookup wordReply 3) (.values three_word_history)

theorem third_trap_instantiation (k : Nat) :
    Instantiation (runtimeHost thirdTrapReply) HostTransport.nativeStore (CallSequence.sourceModule (k+3)) [.func ⟨0⟩]
      (bump (bump (bump (CallSequence.prepared (k+3)).store))) (CallSequence.prepared (k+3)).module .trap := by
  have h₁ : History (runtimeHost thirdTrapReply) (k+3) (k+2) [.int .i32 7] (bump (CallSequence.prepared (k+3)).store) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (runtimeHost thirdTrapReply) (k+3) (k+1) [.int .i32 7, .int .i32 8] (bump (bump (CallSequence.prepared (k+3)).store)) := .values h₁ ⟨rfl, rfl⟩
  exact instantiate_of_outcome (runtime_lookup thirdTrapReply (k+3)) (.trap h₂ ⟨rfl, rfl⟩) trivial
theorem runtime_projected_iff (reply : Nat → NativeResult) (n : Nat)
    (P : Silmaril.Wasm.Execution.Core.Store Unit → Prop) (r : NativeResult) :
    (∃ nt, Instantiation (runtimeHost reply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSequence.Outcome (coreReplies reply) n ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) :=
  projected_instantiation_iff (CallSequence.updating_adequate (fun s => reply s.globals.length) n)
    (CallSequence.updating_lookup (fun s => reply s.globals.length) n) (runtime_reply_lift reply n)
    (runtime_lookup reply n) (runtime_compatible reply) (core_compatible reply) P r

theorem word_no_instantiation (n : Nat) (hn : 0 < n) (t : NativeStore) (m : ModuleInst) (r : NativeResult) :
    ¬ Instantiation (runtimeHost wordReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] t m r := by
  intro h
  have hm := module_exact h
  subst m
  obtain ⟨d, hf, _⟩ := transported_finish (runtime_compatible wordReply) (core_compatible wordReply) h
  exact CallSequence.word_no_finish n hn d r.toCore hf

theorem three_word_terminal : FamilyInversion.Terminal (runtimeHost wordReply)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult (bump (bump (bump (CallSequence.prepared 3).store)))
      (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) :=
  (CallerStart.frame_terminal_iff _ _ _ _ _).mpr (by simp [CallerStart.VoidResult])

theorem transported_three_word : ∃ d,
    Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost wordReply) HostTransport.coreStore (CallSequence.source 3) [.func 0] (CallSequence.entry 3) ∧
    Silmaril.Wasm.Execution.Core.Steps .spec (coreHost wordReply) (CallSequence.entry 3) d ∧
    Transport.CoreRelated (CallerStart.config HostTransport.nativeStore ⟨0⟩
      (.frameResult (bump (bump (bump (CallSequence.prepared 3).store))) (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) d :=
  transported_steps (runtime_compatible wordReply) (core_compatible wordReply) three_word_frame
end Silmaril.Wasm.V1.SOS.CallNative.Proofs
