module
public import Silmaril.Wasm.V1.SOS.CallDivergence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallDivergence.Tests
open Silmaril.Wasm.Execution.Core CallSequence

-- No calls: even a host that offers divergence EVERYWHERE is never invoked.
example (host : HostSemantics Unit) (b : Behaviour Val) : b ∈ behavioursOf .spec host (entry 0) ↔ b = .returns [] := zero_behaviours host b
example : ¬ ReachedD (updatingReplies emptyReply) (fun _ => True) 0 := reached_zero _ _

-- Agreement with installed one-call divergence and complete observations.
example {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop} {S : CallerPolicy.Replies} {oldD : Prop}
    (ha : Adequate host R 1) (hl : Lookup R 1) (hd : DivergenceAdequate host R D 1)
    (old : CallerPolicy.Adequate host S oldD) : ReachedD R D 1 ↔ oldD := by
  rw [← divergence_iff ha hl hd, ← CallerPolicy.divergence_iff old]
  rfl
example {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop} {S : CallerPolicy.Replies} {oldD : Prop}
    (ha : Adequate host R 1) (hl : Lookup R 1) (hd : DivergenceAdequate host R D 1)
    (old : CallerPolicy.Adequate host S oldD) (b : Behaviour Val) :
    ((∃ t r, Outcome R 1 t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ ReachedD R D 1)) ↔
    ((∃ t r, S r t ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ oldD)) := by
  rw [← behaviour_iff ha hl hd b, ← CallerPolicy.behaviour_iff old b]
  rfl

-- Agreement with installed n=2 raw-FIRST classification, including history-dependent stores.
example {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop}
    {F : Values → Store Unit → Prop} {T : Store Unit → Prop}
    {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}
    (ha : Adequate host R 2) (hl : Lookup R 2) (hd : DivergenceAdequate host R D 2)
    (old : SequentialRaw.Adequate host F T G D₀ D₁) :
    ReachedD R D 2 ↔ SequentialRaw.Divergent F D₀ D₁ := by
  rw [← divergence_iff ha hl hd, ← SequentialRaw.divergence_iff old]
  rfl
example {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop}
    {F : Values → Store Unit → Prop} {T : Store Unit → Prop}
    {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}
    (ha : Adequate host R 2) (hl : Lookup R 2) (hd : DivergenceAdequate host R D 2)
    (old : SequentialRaw.Adequate host F T G D₀ D₁) (b : Behaviour Val) :
    ((∃ t r, Outcome R 2 t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ ReachedD R D 2)) ↔
    ((∃ t r, SequentialRaw.Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ SequentialRaw.Divergent F D₀ D₁)) := by
  rw [← behaviour_iff ha hl hd b, ← SequentialRaw.behaviour_iff old b]
  rfl

-- The actual n3 third callback sees TWO mutable globals, accumulated [7,8], but empty arguments.
example : Steps .spec (updatingDHost wordReply (fun s => s.globals.length = 2)) (entry 3)
    (parked 0 [.int .i32 7, .int .i32 8] (bump (bump (store 3)))) := by
  have h₁ : History (updatingReplies wordReply) 3 2 [.int .i32 7] (bump (store 3)) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies wordReply) 3 1 [.int .i32 7, .int .i32 8] (bump (bump (store 3))) := .values h₁ ⟨rfl, rfl⟩
  exact reached_site (updatingD_adequate wordReply _ 3) (updating_lookup wordReply 3) h₂
example : Diverges .spec (updatingDHost wordReply (fun s => s.globals.length = 2)) (entry 3) := third_site_divergence
example (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost wordReply (fun s => s.globals.length = 2)) (entry 3) ↔ b = .diverges := by
  rw [word_behaviours _ 3 (by decide) b]
  have hr := (divergence_iff (updatingD_adequate wordReply _ 3) (updating_lookup wordReply 3)
    (updatingD_divergence wordReply _ 3)).mp third_site_divergence
  simp only [hr, and_true]

-- Supported success can coexist with genuine reachable divergence (not conflated with raw arity blocking).
example (b : Behaviour Val) :
    b ∈ behavioursOf .spec (updatingDHost emptyReply (fun s => s.globals.length = 2)) (entry 3) ↔
      b = .returns [] ∨ b = .diverges := by
  rw [empty_behaviours]
  have hh : History (updatingReplies emptyReply) 3 1 [] (bump (bump (store 3))) := count_segment 2 1 [] (store 3)
  have hr : ReachedD (updatingReplies emptyReply) (fun s => s.globals.length = 2) 3 := ⟨0, [], _, hh, rfl⟩
  simp only [hr, and_true]

-- NONVACUOUS unreachable D: successful histories are inhabited all the way to an ACTUAL final store.
-- D is enabled there, but no calls remain, so this is not a reached host site.
example : History (updatingReplies emptyReply) 3 0 [] ((bump^[3]) (store 3)) := count_history 3
example : ((bump^[3]) (store 3)).globals.length = 3 := rfl
example : updatingDHost emptyReply (fun s => s.globals.length = 3) () ((bump^[3]) (store 3)) [] .diverged :=
  .inr ⟨rfl, rfl, rfl⟩
example : ¬ Diverges .spec (updatingDHost emptyReply (fun s => s.globals.length = 3)) (entry 3) := by
  rw [divergence_iff (updatingD_adequate emptyReply _ 3) (updating_lookup emptyReply 3) (updatingD_divergence emptyReply _ 3)]
  exact final_only_unreached emptyReply 3
example (b : Behaviour Val) : b ∈ behavioursOf .spec (updatingDHost emptyReply (fun s => s.globals.length = 3)) (entry 3) ↔ b = .returns [] := by
  rw [empty_behaviours]
  simp only [final_only_unreached emptyReply 3, and_false, or_false]

-- n4 third trap clears [7,8] and skips the enabled fourth-site D at the real post-trap store.
example : (bump (bump (bump (store 4)))).globals.length = 3 := rfl
example : updatingDHost thirdTrapReply (fun s => s.globals.length = 3) () (bump (bump (bump (store 4)))) [] .diverged :=
  .inr ⟨rfl, rfl, rfl⟩
example (b : Behaviour Val) : b ∈ behavioursOf .spec (updatingDHost thirdTrapReply (fun s => s.globals.length = 3)) (entry 4) ↔ b = .traps :=
  fourth_trap_observations b

example : ¬ Diverges .spec (updatingDHost thirdTrapReply (fun s => s.globals.length = 3)) (entry 4) := by
  rw [divergence_iff (updatingD_adequate thirdTrapReply _ 4) (updating_lookup thirdTrapReply 4) (updatingD_divergence thirdTrapReply _ 4)]
  exact fourth_after_trap_unreached 4

-- The installed finite witnesses now have COMPLETE public observation sets, via independent rank.
example (n : Nat) : behavioursOf .spec (updatingHost emptyReply) (entry n) = {.returns []} := empty_observations n
example (n : Nat) (hn : 0 < n) : behavioursOf .spec (updatingHost wordReply) (entry n) = ∅ := word_observations n hn

-- Equal-major strict residue descent for a real partial trap step, not forced atomic clearing.
example {host : HostSemantics Unit} (t : Store Unit) :
    Step .spec host (trapped (coreValues [.int .i32 7, .int .i32 8]) [] t)
      (trapped (coreValues [.int .i32 7]) [] t) := by
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left
    (.trapInstrs (vs := coreValues [.int .i32 8]) (rest := []) (.inl (by decide))) (coreValues [.int .i32 7])))
example (t : Store Unit) :
    stage (.trapped (coreValues [.int .i32 7]) [] t) = stage (.trapped (coreValues [.int .i32 7, .int .i32 8]) [] t) ∧
    residue (.trapped (coreValues [.int .i32 7]) [] t) < residue (.trapped (coreValues [.int .i32 7, .int .i32 8]) [] t) := by
  simp [stage, residue, coreValues, SequentialRaw.coreValues]

-- Pending instructions can ALSO be discarded only partly; the sum tracks both components.
example {host : HostSemantics Unit} (t : Store Unit) :
    Step .spec host (trapped [] (calls 4) t) (trapped [] (calls 2) t) :=
  .ctxtFrame (.ctxtLabel (Sim.Step.append_right
    (.trapInstrs (vs := []) (rest := calls 2) (.inr (by decide))) (calls 2)))
example (t : Store Unit) : residue (.trapped [] (calls 2) t) < residue (.trapped [] (calls 4) t) := by
  simp [residue, calls]

-- Total absence at the first reached host has NO public observation (not trap/divergence).
example : behavioursOf .spec (fun _ _ _ _ => False) (entry 3) = ∅ := by
  have ha : Adequate (fun _ _ _ _ => False) (fun _ _ _ => False) 3 := by intro k p s hp t r; simp
  have hl : Lookup (fun _ _ _ => False) 3 := by
    apply lookup_of_after
    intro k p s q t hp hr hk; exact False.elim hr
  have hd : DivergenceAdequate (fun _ _ _ _ => False) (fun _ _ _ => False) (fun _ => False) 3 := by
    intro k p s hp; rfl
  have hout : ∀ t r, ¬ Outcome (fun _ _ _ => False) 3 t r := by
    intro t r h
    cases h with
    | values history => cases history with | values _ reply => exact False.elim reply
    | trap _ reply => exact False.elim reply
  ext b
  rw [behaviour_iff ha hl hd b]
  simp [hout, ReachedD]

#print axioms descent
#print axioms no_divergence
#print axioms reached_site
#print axioms site_divergence
#print axioms entry_body_divergence_iff
#print axioms divergence_iff
#print axioms instantiated_divergence_iff
#print axioms behaviour_iff
#print axioms behaviour_cases
#print axioms instantiated_behaviours
#print axioms observations
#print axioms updatingD_adequate
#print axioms updatingD_divergence
#print axioms updating_history_count
#print axioms third_trap_history_bound
#print axioms reached_zero
#print axioms outcome_zero
#print axioms zero_behaviours
#print axioms empty_behaviours
#print axioms word_behaviours
#print axioms final_only_unreached
#print axioms fourth_after_trap_unreached
#print axioms third_site_divergence
#print axioms fourth_trap_observations
#print axioms updatingD_false
#print axioms empty_observations
#print axioms word_observations
end Silmaril.Wasm.V1.SOS.CallDivergence.Tests
