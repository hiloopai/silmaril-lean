module
public import Silmaril.Wasm.V1.SOS.CallerPolicy.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerPolicy
open Silmaril.Wasm.Execution.Core

-- Installed same-store policy is a genuine arbitrary-result instance.
example (Q : NativeResult → Prop) (D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (HostTransport.coreHost Q D) (config .start) ↔
      (∃ r, Q r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := by
  constructor
  · intro hb
    rcases (behaviour_iff (unchanged_adequate Q D) b).mp hb with ⟨t, r, ⟨hr, _⟩, hv, he⟩ | hd
    · exact .inl ⟨r, hr, hv, he⟩
    · exact .inr hd
  · rintro (⟨r, hr, hv, he⟩ | hd)
    · exact (behaviour_iff (unchanged_adequate Q D) b).mpr (.inl ⟨_, r, ⟨hr, rfl⟩, hv, he⟩)
    · exact (behaviour_iff (unchanged_adequate Q D) b).mpr (.inr hd)

-- Installed exact add-global A/D classification is an instance, not a new fixed value proof.
example (A D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (HostMutation.coreHost A D) (config .start) ↔
      (b = .traps ∧ A) ∨ (b = .diverges ∧ D) := by
  simpa [addedReplies, CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore, and_comm] using behaviour_iff (added_adequate A D) b
example (A D : Prop) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec (HostMutation.coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hf : Entry.Finishes .spec (HostMutation.coreHost A D) c d res) :
    ∃ n r, addedNative A r n ∧ CallerStart.VoidResult r ∧ StoreRel n d.store ∧
      d.frame = CallerTransport.frame ∧ res = r.toCore := projected_finish (added_adequate A D) (added_sound A) hc hf

-- Two real permitted returned outcomes, same trap result but distinguishable post-stores.
example : ∃ d e, Entry.Finishes .spec (mixedCore False) (config .start) d .trap ∧
    Entry.Finishes .spec (mixedCore False) (config .start) e .trap ∧ d.store ≠ e.store := by
  refine ⟨config (.done CallerTransport.store .trap),
    config (.done (HostMutation.coreChange CallerTransport.store) .trap),
    (finishes_iff (mixed_adequate False) _ _).mpr ⟨_, .trap, ⟨rfl, .inl rfl⟩, trivial, rfl, rfl⟩,
    (finishes_iff (mixed_adequate False) _ _).mpr ⟨_, .trap, ⟨rfl, .inr rfl⟩, trivial, rfl, rfl⟩, ?_⟩
  intro he
  have hp := congrArg (fun s : Store Unit => s.globals) he
  change [] = _ :: _ at hp
  cases hp

-- BOTH source outcomes pass through both actual instantiation adapters.
example : ∃ c d, Instantiate .spec (mixedCore False) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Entry.Finishes .spec (mixedCore False) c d (.trap : NativeResult).toCore ∧ StoreRel CallerTransport.prepared.store d.store :=
  transported_return (mixed_native_adequate False) (mixed_lime_compatible False) (mixed_core_compatible False)
    _ .trap ⟨rfl, .inl rfl⟩ trivial
example : ∃ c d, Instantiate .spec (mixedCore False) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Entry.Finishes .spec (mixedCore False) c d (.trap : NativeResult).toCore ∧ StoreRel HostMutation.after d.store :=
  transported_return (mixed_native_adequate False) (mixed_lime_compatible False) (mixed_core_compatible False)
    _ .trap ⟨rfl, .inr rfl⟩ trivial
example : Silmaril.Wasm.Lime1.Execution.StoreWF (HostMutation.after.mapCode V1.Func.toLime) ∧
    Silmaril.Wasm.Lime1.Execution.StoreExt (CallerTransport.prepared.store.mapCode V1.Func.toLime)
      (HostMutation.after.mapCode V1.Func.toLime) :=
  allowed_post_preserves (mixed_native_adequate False) (mixed_lime_compatible False) (mixed_core_compatible False)
    _ .trap ⟨rfl, .inr rfl⟩
example (res : Result) :
    (∃ d, Entry.Finishes .spec (mixedCore True) (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation (mixedRuntime True) HostTransport.nativeStore CallerStart.sourceModule
        [.func ⟨0⟩] n (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore :=
  native_result_iff (mixed_adequate True) (mixed_native_adequate True) mixed_sound
    (mixed_lime_compatible True) (mixed_core_compatible True) res
example : ∃ c, Instantiate .spec (mixedCore True) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Diverges .spec (mixedCore True) c := transported_divergence (mixed_native_adequate True)
      (mixed_lime_compatible True) (mixed_core_compatible True) trivial

-- Arity blocks depend on the result, not store preservation.
example (t : Store Unit) : ∀ d, ¬ Step .spec (mixedCore True)
    (config (.frame t (.values [.int .i32 7]))) d := by
  apply (frame_blocked_iff t _).mpr
  simp [CallerStart.VoidResult]
example : Steps .spec (HostTransport.coreHost (fun r => r = .values [.int .i32 7]) False)
    (config .start) (config (.frame CallerTransport.store (.values [.int .i32 7]))) :=
  raw_trace (unchanged_adequate _ _) _ _ ⟨rfl, rfl⟩
example (t : Store Unit) : ¬ Diverges .spec (mixedCore True) (config (.label t .trap)) :=
  post_reply_no_divergence t .trap (.inl rfl)
example : Instantiate .spec (HostTransport.coreHost (fun _ => False) False)
    HostTransport.coreStore CallerTransport.source [.func 0] (config .start) := CallerTransport.exists_entry _
example : ∀ d, ¬ Step .spec (HostTransport.coreHost (fun _ => False) False) (config .host) d :=
  (host_blocked_iff (unchanged_adequate _ _)).mpr ⟨fun _ _ h => h.1, id⟩
example : ¬ Diverges .spec (mixedCore False) (config .start) := no_divergence (mixed_adequate False) id .start

-- No local WF/frontier premise was smuggled into cleanup: even empty post-store exits trap.
example : Step .spec (mixedCore False) (config (.frame {} .trap)) (config (.done {} .trap)) :=
  (frame_step_iff {} .trap _).mpr ⟨trivial, rfl⟩
-- But such destruction cannot be transported under the existing adapter preservation contract.
example (target : HostSemantics Unit) : ¬ Silmaril.Wasm.Lime1.Execution.HostCompatible
    (fun _ _ _ out => out = .returned {} .trap) target := by
  intro hc
  have hp := hc.1 () (CallerTransport.prepared.store.mapCode V1.Func.toLime) [] {} .trap rfl HostMutation.allocated_wf
  obtain ⟨fi, hf, _⟩ := hp.2 0 (.host ⟨[], []⟩ ()) rfl
  cases hf

example (x : Nat) :
    (∃ d, Entry.Finishes .spec (mixedCore False) CallerTransport.entry d .trap ∧ d.store.globals.length = x) ↔
      ∃ t r, mixedReplies r t ∧ CallerStart.VoidResult r ∧ t.globals.length = x ∧ Result.trap = r.toCore :=
  projected_finishes_iff (mixed_adequate False) (fun s => s.globals.length) (CallerTransport.exists_entry _) x .trap

#print axioms projected_finishes_iff
#print axioms callout_step_iff
#print axioms host_step_iff
#print axioms label_successor
#print axioms frame_step_iff
#print axioms next
#print axioms reachable
#print axioms no_divergence
#print axioms prefix_trace
#print axioms divergence_iff
#print axioms raw_trace
#print axioms result_phase
#print axioms finishes_iff
#print axioms behaviour_iff
#print axioms frame_blocked_iff
#print axioms host_blocked_iff
#print axioms no_frame_blocks_iff
#print axioms instantiated_finishes_iff
#print axioms instantiated_behaviours
#print axioms instantiated_divergence_iff
#print axioms projected_finish
#print axioms transported_return
#print axioms native_result_iff
#print axioms native_divergence_iff
#print axioms post_reply_step
#print axioms post_reply_no_divergence
#print axioms allowed_post_preserves
#print axioms transported_divergence
#print axioms terminal_cases
#print axioms unchanged_adequate
#print axioms unchanged_native_adequate
#print axioms unchanged_sound
#print axioms added_adequate
#print axioms added_native_adequate
#print axioms added_sound
#print axioms mixed_adequate
#print axioms mixed_native_adequate
#print axioms mixed_sound
#print axioms mixed_lime_compatible
#print axioms mixed_core_compatible
end Silmaril.Wasm.V1.SOS.CallerPolicy
