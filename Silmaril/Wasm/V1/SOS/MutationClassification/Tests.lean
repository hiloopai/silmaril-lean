module
public import Silmaril.Wasm.V1.SOS.MutationClassification.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.MutationClassification
open Silmaril.Wasm.Execution.Core
open HostMutation (coreHost)

-- All four policy combinations, with non-vacuous actual admission.
example : Instantiate .spec (coreHost False False) HostTransport.coreStore CallerTransport.source [.func 0]
    (config .start) := CallerTransport.exists_entry _
example : behavioursOf .spec (coreHost False False) (config .start) = ∅ := by
  simp only [config]
  rw [instantiated_behaviours False False (CallerTransport.exists_entry _)]
  ext b; simp
example : behavioursOf .spec (coreHost True False) (config .start) = {Behaviour.traps} := by
  simp only [config]
  rw [instantiated_behaviours True False (CallerTransport.exists_entry _)]
  ext b; simp
example : behavioursOf .spec (coreHost False True) (config .start) = {Behaviour.diverges} := by
  simp only [config]
  rw [instantiated_behaviours False True (CallerTransport.exists_entry _)]
  ext b; simp
example : behavioursOf .spec (coreHost True True) (config .start) = {Behaviour.traps, Behaviour.diverges} := by
  simp only [config]
  rw [instantiated_behaviours True True (CallerTransport.exists_entry _)]
  ext b; simp

-- Universal result and reached state, not only the intended adapter-produced path.
example (A D : Prop) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hf : Entry.Finishes .spec (coreHost A D) c d res) :
    A ∧ res = .trap ∧ d.store = after ∧ d.frame = CallerTransport.frame ∧
      HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] ∧
      d.store.funcs.length = 2 ∧ d.store ≠ CallerTransport.store := instantiated_projection A D hc hf
example (A D : Prop) (vs : List Val) :
    ¬ ∃ d, Entry.Finishes .spec (coreHost A D) (config .start) d (.values vs) := by
  rintro ⟨d, hf⟩
  have he := ((finishes_iff A D d (.values vs)).mp hf).2.2
  cases he
example (A D : Prop) (a : Nat) :
    ¬ ∃ d, Entry.Finishes .spec (coreHost A D) (config .start) d (.throw a) := by
  rintro ⟨d, hf⟩
  have he := ((finishes_iff A D d (.throw a)).mp hf).2.2
  cases he

-- Two arbitrarily chosen actual finite paths have the SAME entire final Core state/result.
example (A D : Prop) {c d e : Config Unit} {r t : Result}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hd : Entry.Finishes .spec (coreHost A D) c d r)
    (he : Entry.Finishes .spec (coreHost A D) c e t) : d = e ∧ r = t := by
  obtain ⟨_, rfl, rfl⟩ := (instantiated_finishes_iff A D hc d r).mp hd
  obtain ⟨_, rfl, rfl⟩ := (instantiated_finishes_iff A D hc e t).mp he
  exact ⟨rfl, rfl⟩

-- Post-reply administrative steps cannot call the host or mutate the changed store/frame.
example (host : HostSemantics Unit) {d : Config Unit}
    (h : Step .spec host (config .label) d) : d.store = after ∧ d.frame = CallerTransport.frame :=
  ⟨(post_reply_step (.inl rfl) h).1, (post_reply_step (.inl rfl) h).2.1⟩
example : ¬ Diverges .spec (coreHost True True) (config .label) := post_reply_no_divergence _ _ (.inl rfl)
example : after.globals = [HostMutation.global.toCore] ∧ after.funcs = CallerTransport.store.funcs := ⟨rfl, rfl⟩

-- Keep the real both-adapter witness; the new theorem classifies ITS final state too.
example : ∃ c d, Instantiate .spec (coreHost True True) HostTransport.coreStore CallerTransport.source [.func 0] c ∧
    Entry.Finishes .spec (coreHost True True) c d .trap ∧ d = config .done ∧
    Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = (HostMutation.after.mapCode V1.Func.toLime).toCore := by
  obtain ⟨c, d, hc, hf, hp⟩ := HostMutation.transported True True trivial
  exact ⟨c, d, hc, hf, ((instantiated_finishes_iff True True hc d .trap).mp hf).2.1, hp⟩
example : Diverges .spec (coreHost True True) (config .start) := (divergence_iff _ _).mpr trivial
example : ¬ Diverges .spec (coreHost True False) (config .start) := no_divergence _ _ id .start
example : Step .spec (coreHost True True) (config .host) (config .host) :=
  (host_step_iff _ _ _).mpr (.inr ⟨trivial, rfl⟩)
example : Steps .spec (coreHost False False) (config .start) (config .host) := HostMutation.host_reached _ _
example : ∀ d, ¬ Step .spec (coreHost False False) (config .host) d := (host_blocked_iff _ _).mpr ⟨id, id⟩

-- Destruction remains incompatible, unlike the actual represented global addition.
example (target : HostSemantics Unit) : ¬ Silmaril.Wasm.Lime1.Execution.HostCompatible
    (fun _ _ _ out => out = .returned {} .trap) target := by
  intro hc
  have hp := hc.1 () (CallerTransport.prepared.store.mapCode V1.Func.toLime) [] {} .trap rfl HostMutation.allocated_wf
  obtain ⟨fi, hf, _⟩ := hp.2 0 (.host ⟨[], []⟩ ()) rfl
  cases hf

#print axioms callout_step_iff
#print axioms host_step_iff
#print axioms label_successor
#print axioms frame_successor
#print axioms next
#print axioms reachable
#print axioms no_divergence
#print axioms divergence_iff
#print axioms result_phase
#print axioms finishes_only
#print axioms finishes_iff
#print axioms behaviour_iff
#print axioms post_reply_step
#print axioms instantiated_finishes_iff
#print axioms instantiated_projection
#print axioms instantiated_divergence_iff
#print axioms instantiated_behaviours
#print axioms native_result_iff
#print axioms native_divergence_iff
#print axioms host_blocked_iff
#print axioms instantiated_native_result_iff
#print axioms instantiated_native_divergence_iff
#print axioms post_reply_no_divergence
#print axioms CallerTransport.start_successor
#print axioms CallerTransport.invoke_successor
#print axioms CallerTransport.call_successor
#print axioms CallerTransport.host_context_inv
#print axioms CallerTransport.label_result_exit
#print axioms CallerTransport.frame_result_exit
end Silmaril.Wasm.V1.SOS.MutationClassification
