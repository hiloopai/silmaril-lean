module
public import Silmaril.Wasm.V1.SOS.CallNative.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Tests
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

-- Grounding at installed n0/n1/n2: exact actual functions/modules, not renamed simulations.
example : CallSequence.function 0 = NopFamily.function 0 := rfl
example : CallSequence.sourceModule 1 = CallerStart.sourceModule := rfl
example : CallSequence.prepared 1 = CallerStart.prepared HostTransport.nativeStore ⟨0⟩ := rfl
example : CallSequence.sourceModule 2 = SequentialRaw.sourceModule := rfl
example : CallSequence.prepared 2 = SequentialRaw.prepared := rfl
example (s : NativeStore) (is : List Admin) : wrap s is = SequentialRaw.nativeWrap s is := rfl
example (host : NativeHost) : Instantiation host HostTransport.nativeStore (CallSequence.sourceModule 0) [.func ⟨0⟩]
    (CallSequence.prepared 0).store (CallSequence.prepared 0).module (.values []) := zero_instantiation host

-- Arbitrary tail, ordered concatenation, empty SECOND response retains accumulated values.
example {host : NativeHost} (s t : NativeStore) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t (.values []))) :
    Steps host (wrap s (values [.int .i32 7] ++ .source (.call ⟨0⟩) :: tail))
      (wrap t (values [.int .i32 7] ++ tail)) := by
  simpa only [List.append_nil] using continuation_values s t [.int .i32 7] [] tail hf hh
example {host : NativeHost} (s t : NativeStore) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hh : host () s [] (.returned t (.values [.int .i32 8]))) :
    Steps host (wrap s (values [.int .i32 7] ++ .source (.call ⟨0⟩) :: tail))
      (wrap t (values [.int .i32 7, .int .i32 8] ++ tail)) := continuation_values s t _ _ tail hf hh
example {host : NativeHost} (t : NativeStore) (p : Values) (tail : List Admin) :
    Steps host (wrap t (values p ++ .trap :: tail)) (wrap t [.trap]) := clear_trap t p tail

-- No native run or termination assumption: actual all-n native changing-store success.
example (n : Nat) : Instantiation (runtimeHost emptyReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
    ((bump^[n]) (CallSequence.prepared n).store) (CallSequence.prepared n).module (.values []) := count_instantiation n
example : ((bump^[3]) (CallSequence.prepared 3).store).globals = List.replicate 3 HostMutation.global := count_globals 3
example : Instantiation (runtimeHost emptyReply) HostTransport.nativeStore (CallSequence.sourceModule 3) [.func ⟨0⟩]
    ((bump^[3]) (CallSequence.prepared 3).store) (CallSequence.prepared 3).module (.values []) := count_instantiation 3
example : Steps (runtimeHost wordReply) (NoStart.initial (CallSequence.prepared 3))
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult (bump (bump (bump (CallSequence.prepared 3).store)))
      (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) := three_word_frame
example : FamilyInversion.Terminal (runtimeHost wordReply)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult (bump (bump (bump (CallSequence.prepared 3).store)))
      (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) := three_word_terminal
example (n : Nat) (hn : 0 < n) (s : NativeStore) (m : ModuleInst) (r : NativeResult) :
    ¬ Instantiation (runtimeHost wordReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] s m r :=
  word_no_instantiation n hn s m r
example : Instantiation (runtimeHost thirdTrapReply) HostTransport.nativeStore (CallSequence.sourceModule 4) [.func ⟨0⟩]
    (bump (bump (bump (CallSequence.prepared 4).store))) (CallSequence.prepared 4).module .trap := third_trap_instantiation 1

-- The second and THIRD sites must extend an ALREADY CHOSEN native first-history endpoint.
-- In particular the third reply is at nt produced by the second lift, never a reset store.
example {ns : NativeStore}
    (hn : History (runtimeHost wordReply) 3 2 [.int .i32 7] ns)
    (hrel : CallerPolicy.StoreRel ns (CallSequence.bump (CallSequence.store 3))) :
    ∃ nt nu, runtimeHost wordReply () ns [] (.returned nt (.values [.int .i32 8])) ∧
      runtimeHost wordReply () nt [] (.returned nu (.values [.int .i32 9])) ∧
      History (runtimeHost wordReply) 3 0 [.int .i32 7, .int .i32 8, .int .i32 9] nu ∧
      CallerPolicy.StoreRel nu (CallSequence.bump (CallSequence.bump (CallSequence.bump (CallSequence.store 3)))) := by
  have hc₁ : CallSequence.History (coreReplies wordReply) 3 2 [.int .i32 7] (CallSequence.bump (CallSequence.store 3)) :=
    .values .initial ⟨rfl, rfl⟩
  have hc₂ : CallSequence.History (coreReplies wordReply) 3 1 [.int .i32 7, .int .i32 8] (CallSequence.bump (CallSequence.bump (CallSequence.store 3))) :=
    .values hc₁ ⟨rfl, rfl⟩
  obtain ⟨nt, hh₂, hr₂⟩ := runtime_reply_lift wordReply 3 1 [.int .i32 7] _ hc₁ ns hn hrel (.values [.int .i32 8]) _ ⟨rfl, rfl⟩
  have hn₂ : History (runtimeHost wordReply) 3 1 [.int .i32 7, .int .i32 8] nt := .values hn hh₂
  obtain ⟨nu, hh₃, hr₃⟩ := runtime_reply_lift wordReply 3 0 [.int .i32 7, .int .i32 8] _ hc₂ nt hn₂ hr₂ (.values [.int .i32 9]) _ ⟨rfl, rfl⟩
  exact ⟨nt, nu, hh₂, hh₃, .values hn₂ hh₃, hr₃⟩

-- Exact projection, BOTH compatibility contracts, reverse lifting and lookups discharged.
example (n : Nat) (P : Silmaril.Wasm.Execution.Core.Store Unit → Prop) (r : NativeResult) :
    (∃ s, Instantiation (runtimeHost emptyReply) HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      s (CallSequence.prepared n).module r ∧ P ((s.mapCode V1.Func.toLime).toCore)) ↔
    ∃ t, CallSequence.Outcome (coreReplies emptyReply) n t r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase t) := runtime_projected_iff emptyReply n P r
example : ∃ d,
    Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost wordReply) HostTransport.coreStore (CallSequence.source 3) [.func 0] (CallSequence.entry 3) ∧
    Silmaril.Wasm.Execution.Core.Steps .spec (coreHost wordReply) (CallSequence.entry 3) d ∧
    Transport.CoreRelated (CallerStart.config HostTransport.nativeStore ⟨0⟩
      (.frameResult (bump (bump (bump (CallSequence.prepared 3).store))) (.values [.int .i32 7, .int .i32 8, .int .i32 9]))) d := transported_three_word

-- Only NONFINAL replies need lookup. Destructive final empty reply finishes LOCALLY;
-- this is deliberately NOT a compatibility/StoreExt proof.
private def dropHost : NativeHost := fun _ _ args out => args = [] ∧ out = .returned {} (.values [])
example : Instantiation dropHost HostTransport.nativeStore (CallSequence.sourceModule 1) [.func ⟨0⟩]
    {} (CallSequence.prepared 1).module (.values []) := by
  have hl : Lookup dropHost 1 := by
    apply lookup_of_after
    intro k p s q t hp hh hk
    have hb := segment_remaining_le hp
    omega
  exact instantiate_of_outcome hl (.values (.values .initial ⟨rfl, rfl⟩)) rfl
example : ¬ Lookup dropHost 2 := by
  intro hl
  have hp : History dropHost 2 1 [] {} := .values .initial ⟨rfl, rfl⟩
  have hf := hl 0 [] {} hp
  cases hf

-- BOTH forward contracts can hold vacuously while reverse reply lifting FAILS
-- at an inhabited, actual initial host site; they cannot supply the converse.
example : (HostSemantics.Compatible (H := Unit) V1.Func.toLime (fun _ _ _ _ => False) (fun _ _ _ _ => False)) ∧
    (Silmaril.Wasm.Lime1.Execution.HostCompatible (fun _ _ _ _ => False) (coreHost emptyReply)) ∧
    ¬ ReplyLift (fun _ _ _ _ => False) (coreReplies emptyReply) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h s args out ho; exact False.elim ho
  · constructor
    · intro h s args t r ho hwf; exact False.elim ho
    · intro h s args out sc ho hs; exact False.elim ho
  · intro h
    obtain ⟨nt, hh, _⟩ := h 0 [] (CallSequence.store 1) .initial (CallSequence.prepared 1).store .initial
      (initial_related 1) (.values []) (CallSequence.bump (CallSequence.store 1)) ⟨rfl, rfl⟩
    exact hh

#print axioms call_step
#print axioms host_return
#print axioms continuation_values
#print axioms clear_trap
#print axioms continuation_trap
#print axioms segment_remaining_le
#print axioms segment_trans
#print axioms lookup_of_after
#print axioms segment_continuation
#print axioms initial_body
#print axioms history_reached
#print axioms outcome_frame
#print axioms instantiate_of_outcome
#print axioms initial_related
#print axioms history_lift
#print axioms outcome_lift
#print axioms native_of_core_outcome
#print axioms transported_finish
#print axioms projected_instantiation_iff
#print axioms module_exact
#print axioms finite_iff
#print axioms projected_finish
#print axioms bump_wf
#print axioms bump_frontier
#print axioms erase_bump
#print axioms bump_square
#print axioms related_length
#print axioms related_bump
#print axioms runtime_compatible
#print axioms core_compatible
#print axioms runtime_history_funcs
#print axioms runtime_lookup
#print axioms runtime_reply_lift
#print axioms allocated_wf
#print axioms initial_core_related
#print axioms transported_steps
#print axioms transported_history
#print axioms lookup_zero
#print axioms zero_instantiation
#print axioms count_segment
#print axioms count_history
#print axioms count_instantiation
#print axioms count_globals
#print axioms three_word_history
#print axioms three_word_frame
#print axioms third_trap_instantiation
#print axioms runtime_projected_iff
#print axioms word_no_instantiation
#print axioms three_word_terminal
#print axioms transported_three_word
#print axioms generic_call_step
#print axioms generic_host_return
#print axioms generic_continuation_values
#print axioms generic_clear_trap
#print axioms generic_continuation_trap
end Silmaril.Wasm.V1.SOS.CallNative.Tests
