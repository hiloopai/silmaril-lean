module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw
open Silmaril.Wasm.Execution.Core

def word : Silmaril.Wasm.Execution.Runtime.Value := .int .i32 7
def nextWord : Silmaril.Wasm.Execution.Runtime.Value := .int .i32 8

-- The same actual module/preparer, with two calls and the allocated two-function store.
example : V1.Execution.prepare? HostTransport.nativeStore sourceModule [.func ⟨0⟩] = some prepared := SequentialStart.prepare_exact
example : SequentialStart.function.body = [.call ⟨0⟩, .call ⟨0⟩] ∧ prepared.store.funcs.length = 2 := ⟨rfl, rfl⟩

-- A raw first value reaches the real second lookup; the changed store and prefix both survive.
example : V1.Execution.Steps (runtimeHost [word] True True false (.values []) False False)
    (NoStart.initial prepared) (nativeWrap nativeChanged (V1.Execution.values [word] ++ [.invoke ⟨0⟩])) :=
  native_second_reached _ [word] nativeChanged ⟨rfl, rfl, rfl, trivial⟩
example : Steps .spec (coreHost [word] True True false (.values []) False False) (config .start)
    (config (.secondHost [word] changed)) :=
  second_prefix (adequate [word] True True false (.values []) False False) [word] changed ⟨trivial, rfl, rfl, rfl⟩
example : (config (.secondHost [word] changed)).store.globals = [HostMutation.global.toCore] ∧
    changed.funcs[0]? = some HostTransport.hostFunction := ⟨rfl, rfl⟩
example : ¬ coreHost [word] True True false (.values []) False False () changed (coreValues [word]) (.returned changed (.values [])) := by
  simp [coreHost, coreValues]

-- EMPTY second reply does not erase the first value: actual native/Core frame states.
example : V1.Execution.Steps (runtimeHost [word] True True false (.values []) False False) (NoStart.initial prepared)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (.values [word]))) := native_countertrace [word] (.values [])
example : Steps .spec (coreHost [word] True True false (.values []) False False) (config .start)
    (config (.frame changed (.values [word]))) := core_countertrace [word] (.values [])
example : ∀ d, ¬ Step .spec (coreHost [word] True True false (.values []) False False)
    (config (.frame changed (.values [word]))) d := by
  apply (CallerPolicy.frame_blocked_iff _ _).mpr
  simp [CallerStart.VoidResult]
example : FamilyInversion.Terminal (runtimeHost [word] True True false (.values []) False False)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (.values [word]))) := by
  apply (CallerStart.frame_terminal_iff _ _ _ _ _).mpr
  simp [CallerStart.VoidResult]
example : ¬ ∃ n r, V1.Execution.Instantiation (runtimeHost [word] True True false (.values []) False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r := values_second_no_native [word] [] (by simp)
example : behavioursOf .spec (coreHost [word] True True false (.values []) False False) (config .start) = ∅ := by
  rw [values_second_observations]
  ext b
  simp

-- NONEMPTY second replies concatenate, in order, rather than replace or discard the first prefix.
example : Steps .spec (coreHost [word] True True false (.values [nextWord]) False False) (config .start)
    (config (.frame changed (.values [word, nextWord]))) := core_countertrace [word] (.values [nextWord])
example : V1.Execution.Steps (runtimeHost [word] True True false (.values [nextWord]) False False) (NoStart.initial prepared)
    (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (.values [word, nextWord]))) :=
  native_countertrace [word] (.values [nextWord])
example : ¬ ∃ n r, V1.Execution.Instantiation (runtimeHost [word] True True false (.values [nextWord]) False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r := values_second_no_native [word] [nextWord] (by simp)
example (p q : Values) (t : Store Unit) (d : Config Unit) :
    Step .spec (coreHost p True True false (.values q) False False) (config (.frame t (.values (p ++ q)))) d ↔
      p = [] ∧ q = [] ∧ d = config (.done t (.values (p ++ q))) := values_frame_step_iff p q t d

-- Genuine adapter transport of the blocked raw trace, not a selected expected Core run.
example : ∃ c d, Instantiate .spec (coreHost [word] True True false (.values []) False False) HostTransport.coreStore source [.func 0] c ∧
    Steps .spec (coreHost [word] True True false (.values []) False False) c d ∧
    Transport.CoreRelated (CallerStart.config HostTransport.nativeStore ⟨0⟩ (.frameResult nativeChanged (.values [word]))) d :=
  transported_countertrace [word] (.values [])

-- A second TRAP really clears the prefix. Actual native instantiation and both adapters.
example : V1.Execution.Instantiation (runtimeHost [word] True True false .trap False False)
    HostTransport.nativeStore sourceModule [.func ⟨0⟩] nativeChanged prepared.module .trap := native_trap [word]
example : ∃ c d, Instantiate .spec (coreHost [word] True True false .trap False False) HostTransport.coreStore source [.func 0] c ∧
    Entry.Finishes .spec (coreHost [word] True True false .trap False False) c d .trap ∧
    Behaviour.traps ∈ behavioursOf .spec (coreHost [word] True True false .trap False False) c ∧
    CallerPolicy.StoreRel nativeChanged d.store ∧ HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] := transported_trap [word]
example : behavioursOf .spec (coreHost [word] True True false .trap False False) (config .start) = {Behaviour.traps} := trap_second_observations [word]

-- The multiple-value trap residue is ACTUALLY reached by this two-call module.
example : Steps .spec (coreHost [word, nextWord] True True false .trap False False) (config .start)
    (config (.trap (coreValues [word, nextWord]) changed)) := by
  have ha := adequate [word, nextWord] True True false .trap False False
  exact (second_prefix ha [word, nextWord] changed ⟨trivial, rfl, rfl, rfl⟩).trans
    (Relation.ReflTransGen.single ((second_host_iff ha [word, nextWord] changed ⟨trivial, rfl, rfl, rfl⟩ _).mpr
      (.inr (.inl ⟨changed, ⟨trivial, rfl, rfl⟩, rfl⟩))))
example : stage (.trap (coreValues [word]) changed) = stage (.trap (coreValues [word, nextWord]) changed) ∧
    residue (.trap (coreValues [word]) changed) < residue (.trap (coreValues [word, nextWord]) changed) := by decide

-- Actual partial trap cleanup: not every trap step must clear the whole prefix at once.
example (host : HostSemantics Unit) (t : Store Unit) :
    Step .spec host (config (.trap (coreValues [word, nextWord]) t)) (config (.trap (coreValues [word]) t)) :=
  .ctxtFrame (.ctxtLabel (Sim.Step.vals_left
    (.trapInstrs (vs := [nextWord.toCore]) (rest := []) (.inl (by decide))) [word.toCore]))
example (host : HostSemantics Unit) (w : List Val) (t : Store Unit) :
    ¬ Diverges .spec host (config (.trap w t)) := trap_no_divergence host w t

-- Empty combined values still succeed when BOTH replies are empty.
example : behavioursOf .spec (coreHost [] True True false (.values []) False False) (config .start) = {Behaviour.returns []} := by
  rw [values_second_observations]
  ext b
  simp

-- D1 is counted only at reachable sites, with the actual prefix retained in the loop.
example : ∃ c, Instantiate .spec (coreHost [word] True False false (.values []) False True) HostTransport.coreStore source [.func 0] c ∧
    Diverges .spec (coreHost [word] True False false (.values []) False True) c := transported_second_divergence [word]
example : behavioursOf .spec (coreHost [word] True True false (.values []) False True) (config .start) = {Behaviour.diverges} := by
  ext b
  rw [behaviour_iff (adequate [word] True True false (.values []) False True)]
  simp [Returned, firstSuccess, firstTrap, SequentialStart.firstTrap, secondReply, SequentialStart.secondReply,
    Divergent, appendResult, CallerStart.VoidResult]
example : behavioursOf .spec (coreHost [word] True True false .trap False True) (config .start) = {Behaviour.traps, Behaviour.diverges} := by
  ext b
  rw [behaviour_iff (adequate [word] True True false .trap False True)]
  simp [Returned, firstSuccess, firstTrap, SequentialStart.firstTrap, secondReply, SequentialStart.secondReply,
    Divergent, appendResult, CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]

-- No first response: admitted, parked, no divergence even though the unreachable second predicate is true.
example : Instantiate .spec (coreHost [word] False True false .trap False True) HostTransport.coreStore source [.func 0] (config .start) := SequentialStart.exists_entry _
example : ∀ d, ¬ Step .spec (coreHost [word] False True false .trap False True) (config .firstHost) d := by
  apply (first_blocked_iff (adequate [word] False True false .trap False True)).mpr
  simp [firstSuccess, firstTrap, SequentialStart.firstTrap]
example : ¬ Diverges .spec (coreHost [word] False True false .trap False True) (config .start) := by
  apply no_divergence (adequate [word] False True false .trap False True)
  simp [Divergent, firstSuccess]

-- Second absence is reached with the first value, not conflated with arity blocking or divergence.
example : Steps .spec (coreHost [word] True False false (.values []) False False) (config .start) (config (.secondHost [word] changed)) :=
  second_prefix (adequate [word] True False false (.values []) False False) [word] changed ⟨trivial, rfl, rfl, rfl⟩
example : ∀ d, ¬ Step .spec (coreHost [word] True False false (.values []) False False) (config (.secondHost [word] changed)) d := by
  apply (second_blocked_iff (adequate [word] True False false (.values []) False False) [word] changed ⟨trivial, rfl, rfl, rfl⟩).mpr
  simp [secondReply, SequentialStart.secondReply]

-- Non-vacuous unreachable-D1 regression with an inhabited raw-first F.
example : (∃ p s, firstSuccess [word] True false p s) ∧ store.globals.isEmpty = true ∧
    ¬ Diverges .spec (coreHost [word] True True false (.values []) False False) (config .start) := by
  refine ⟨⟨[word], changed, trivial, rfl, rfl, rfl⟩, rfl, ?_⟩
  have old := adequate [word] True True false (.values []) False False
  have ha : Adequate (coreHost [word] True True false (.values []) False False)
      (firstSuccess [word] True false) (firstTrap True false) (secondReply True (.values [])) False
      (fun s => s.globals.isEmpty = true) := by
    refine ⟨old.first, old.firstDiv, old.second, ?_, old.hostLookup⟩
    rintro p s ⟨hA, hE, hp, rfl⟩
    simpa only [show changed.globals.isEmpty = false from rfl, Bool.false_eq_true] using
      old.secondDiv p changed ⟨hA, hE, hp, rfl⟩
  apply no_divergence ha
  rintro (hd | ⟨p, s, ⟨_, _, _, rfl⟩, hd⟩)
  · exact hd
  · cases hd

-- Reflection is generic in raw first values and raw second results, under separately proved contracts.
example (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost p A B E q D₀ D₁) (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation (runtimeHost p A B E q D₀ D₁) HostTransport.nativeStore sourceModule
        [.func ⟨0⟩] n prepared.module r ∧ res = r.toCore :=
  native_result_iff (adequate p A B E q D₀ D₁) (reply_sound p A B E q D₀ D₁)
    (lime_compatible p A B E q D₀ D₁) (core_compatible p A B E q D₀ D₁) res
example (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Diverges .spec (coreHost p A B E q D₀ D₁) (config .start) ↔
      V1.Execution.InstantiationDiverges (runtimeHost p A B E q D₀ D₁) HostTransport.nativeStore sourceModule [.func ⟨0⟩] :=
  native_divergence_iff (adequate p A B E q D₀ D₁) (reply_sound p A B E q D₀ D₁)
    (lime_compatible p A B E q D₀ D₁) (core_compatible p A B E q D₀ D₁)
-- Early trap skips call2 even though a raw prefix was configured and D1 is enabled.
example : behavioursOf .spec (coreHost [word] True False true (.values []) False True) (config .start) = {Behaviour.traps} := by
  ext b
  rw [behaviour_iff (adequate [word] True False true (.values []) False True)]
  simp [Returned, firstSuccess, firstTrap, SequentialStart.firstTrap, Divergent,
    CallerStart.VoidResult, Silmaril.Wasm.Execution.Runtime.Result.toCore]

#print axioms call_continuation_inv
#print axioms host_continuation_inv
#print axioms host_continuation_return
#print axioms host_continuation_div
#print axioms void_append
#print axioms native_second_reached
#print axioms native_raw_two
#print axioms native_two
#print axioms native_second_divergence
#print axioms trap_inv
#print axioms first_host_iff
#print axioms second_host_iff
#print axioms second_call_inv
#print axioms reachable
#print axioms no_divergence
#print axioms first_prefix
#print axioms second_prefix
#print axioms divergence_iff
#print axioms clear_trap
#print axioms raw_trace
#print axioms finishes_iff
#print axioms instantiated_finishes_iff
#print axioms behaviour_iff
#print axioms native_result_iff
#print axioms native_divergence_iff
#print axioms projected_finish
#print axioms native_second_correspondence
#print axioms trap_no_divergence
#print axioms all_replies_supported_iff
#print axioms values_frame_step_iff
#print axioms empty_second_trace
#print axioms second_blocked_iff
#print axioms instantiated_behaviours
#print axioms instantiated_divergence_iff
#print axioms projected_finishes_iff
#print axioms first_blocked_iff
#print axioms adequate
#print axioms reply_sound
#print axioms lime_compatible
#print axioms core_compatible
#print axioms native_countertrace
#print axioms core_countertrace
#print axioms native_trap
#print axioms transported_trap
#print axioms initial_related
#print axioms transported_countertrace
#print axioms transported_second_divergence
#print axioms values_second_observations
#print axioms trap_second_observations
#print axioms values_second_no_native
#print axioms generic_call_inv
#print axioms generic_host_inv
#print axioms generic_host_return
#print axioms generic_host_div

end Silmaril.Wasm.V1.SOS.SequentialRaw
