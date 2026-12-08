module
public import Silmaril.Wasm.V1.SOS.CallSequence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Tests
open Silmaril.Wasm.Execution.Core

-- Ground the actual family in the installed source programs, not a substitute runner.
example : function 0 = NopFamily.function 0 := rfl
example : function 1 = CallerStart.function := rfl
example : sourceModule 1 = CallerStart.sourceModule := rfl
example : entry 1 = CallerTransport.entry := rfl
example : function 2 = SequentialStart.function := rfl
example : sourceModule 2 = SequentialStart.sourceModule := rfl
example : entry 2 = SequentialRaw.config .start := rfl
example : store 2 = SequentialRaw.store := rfl
example (n : Nat) (host : HostSemantics Unit) :
    Instantiate .spec host HostTransport.coreStore (source n) [.func 0] (entry n) := exists_entry n host

-- Zero calls still allocate a genuine DEFINED start with an unused import.
-- This source differs from the no-import NopFamily; only its empty function agrees.
example : Entry.Finishes .spec (updatingHost wordReply) (entry 0) (done (store 0) (.values [])) (.values []) := by
  have ha : Adequate (updatingHost wordReply) (updatingReplies wordReply) 0 := updating_adequate wordReply 0
  have hl := updating_lookup wordReply 0
  exact (finishes_iff ha hl _ _).mpr ⟨_, .values [], .values .initial, rfl, rfl, rfl⟩

-- Installed one-call finite characterization and new family characterize the SAME real entry.
example {host : HostSemantics Unit} {R : Replies} {S : CallerPolicy.Replies} {D : Prop}
    (ha : Adequate host R 1) (hl : Lookup R 1) (old : CallerPolicy.Adequate host S D) (d : Config Unit) (res : Result) :
    (∃ t r, Outcome R 1 t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore) ↔
    (∃ t r, S r t ∧ CallerStart.VoidResult r ∧ d = CallerPolicy.config (.done t r) ∧ res = r.toCore) := by
  rw [← finishes_iff ha hl d res, ← CallerPolicy.finishes_iff old d res]
  rfl

-- Likewise the n=2 raw-FIRST classifier, with independently explicit exact policies.
example {host : HostSemantics Unit} {R : Replies}
    {F : Values → Store Unit → Prop} {T : Store Unit → Prop}
    {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}
    (ha : Adequate host R 2) (hl : Lookup R 2) (old : SequentialRaw.Adequate host F T G D₀ D₁)
    (d : Config Unit) (res : Result) :
    (∃ t r, Outcome R 2 t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore) ↔
    (∃ t r, SequentialRaw.Returned F T G t r ∧ CallerStart.VoidResult r ∧
      d = SequentialRaw.config (.done t r) ∧ res = r.toCore) := by
  rw [← finishes_iff ha hl d res, ← SequentialRaw.finishes_iff old d res]
  rfl

-- Segment composition really changes beginning/ending counts, values and stores.
example {R : Replies} {a b c : Nat} {p q r : Values} {s t u : Store Unit}
    (left : Segment R a p s b q t) (right : Segment R b q t c r u) : Segment R a p s c r u := segment_trans left right

-- The concrete empty-reply policy succeeds for EVERY n, not just three.
example (n : Nat) : Entry.Finishes .spec (updatingHost emptyReply) (entry n)
    (done ((bump^[n]) (store n)) (.values [])) (.values []) := count_finish n
example : ((bump^[3]) (store 3)).globals = [HostMutation.global.toCore, HostMutation.global.toCore, HostMutation.global.toCore] :=
  count_globals 3
example : (bump (bump (bump (store 3)))).funcs.length = 2 := rfl
example : (bump (store 3)).globals.length = 1 := rfl
example : (bump (bump (store 3))).globals.length = 2 := rfl

-- Actual third-site execution observes the actual store and keeps ordered [7,8].
example : Steps .spec (updatingHost wordReply) (entry 3)
    (parked 0 [.int .i32 7, .int .i32 8] (bump (bump (store 3)))) := three_third_seen
example : updatingHost wordReply () (bump (bump (store 3))) []
    (.returned (bump (bump (bump (store 3)))) (.values (coreValues [.int .i32 9]))) := ⟨rfl, rfl⟩
example : Terminal (updatingHost wordReply)
    (resultFrame (bump (bump (bump (store 3)))) (.values [.int .i32 7, .int .i32 8, .int .i32 9])) := three_numeric_blocked.2

example (d : Config Unit) (res : Result) : ¬ Entry.Finishes .spec (updatingHost wordReply) (entry 3) d res :=
  word_no_finish 3 (by decide) d res
-- More than the old two-call program: third trap clears [7,8] AND discards a fourth pending call.
example : Entry.Finishes .spec (updatingHost thirdTrapReply) (entry 4)
    (done (bump (bump (bump (store 4)))) .trap) .trap := third_trap_finish 1

-- A second empty result does NOT erase a first numeric prefix; the new continuation is arbitrary-tail.
example {host : HostSemantics Unit} {s t : Store Unit}
    (hf : s.funcs[0]? = some HostTransport.hostFunction) (hh : host () s [] (.returned t (.values []))) :
    Steps .spec host (body 1 [.int .i32 7] s) (body 0 [.int .i32 7] t) := by
  simpa [body, calls] using continuation_values s t [.int .i32 7] [] [] hf hh

-- Numeric accumulation blocks only at the final FRAME, not while calls remain.
example {host : HostSemantics Unit} {s : Store Unit}
    (hf : s.funcs[0]? = some HostTransport.hostFunction) :
    Step .spec host (body 3 [.int .i32 7] s) (parked 2 [.int .i32 7] s) :=
  call_continuation_step s (coreValues [.int .i32 7]) (calls 2) hf
example {host : HostSemantics Unit} (s : Store Unit) : Terminal host (resultFrame s (.values [.int .i32 7])) :=
  (frame_terminal_iff s _).mpr (by simp [CallerStart.VoidResult])

-- Trap cleanup discards ALL remaining calls and values at ANY store/host, without WF/frontier premises.
example {host : HostSemantics Unit} (s : Store Unit) : Steps .spec host
    (trapped (coreValues [.int .i32 7, .int .i32 8]) (calls 17) s) (done s .trap) := trapped_cleanup _ _ _

-- No first reply is not failed admission, and not explicit host divergence.
example {n : Nat} : Adequate (fun _ _ _ _ => False) (fun _ _ _ => False) n := by
  intro k p s hp t r; simp
example {n : Nat} : Lookup (fun _ _ _ => False) n := by
  apply lookup_of_after
  intro k p s q t hp hr hk; exact False.elim hr
example : HostBlocked (fun _ _ _ _ => False) (fun _ _ _ => False) 3 (parked 2 [] (store 3)) :=
  ⟨2, [], store 3, .initial, rfl, fun _ _ h => h, fun h => h⟩

-- Actual first absence: admission still succeeds, but no Step/result at the reached host.
example : Steps .spec (fun _ _ _ _ => False) (entry 3) (parked 2 [] (store 3)) ∧
    Terminal (fun _ _ _ _ => False) (parked 2 [] (store 3)) := by
  have ha : Adequate (fun _ _ _ _ => False) (fun _ _ _ => False) 3 := by
    intro k p s hp t r; simp
  have hl : Lookup (fun _ _ _ => False) 3 := by
    apply lookup_of_after
    intro k p s q t hp hr hk; exact False.elim hr
  exact (entry_terminal_cases ha hl _).mpr (.inl ⟨2, [], store 3, .initial, rfl, fun _ _ h => h, fun h => h⟩)

-- Second absence is separately reached AFTER a real first response/store update.
def oneReplies : Replies := fun s r t => s.globals = [] ∧ updatingReplies emptyReply s r t
def oneHost : HostSemantics Unit := fun h s args out => s.globals = [] ∧ updatingHost emptyReply h s args out
example : HostBlocked oneHost oneReplies 3 (parked 1 [] (bump (store 3))) := by
  have hp : History oneReplies 3 2 [] (bump (store 3)) := .values .initial ⟨rfl, rfl, rfl⟩
  exact ⟨1, [], _, hp, rfl, (fun q t h => by cases h.1), (fun h => by cases h.1)⟩
example : Steps .spec oneHost (entry 3) (parked 1 [] (bump (store 3))) ∧
    Terminal oneHost (parked 1 [] (bump (store 3))) := by
  have ha : Adequate oneHost oneReplies 3 := by
    intro k p s hp t r
    constructor
    · rintro ⟨hg, _, he⟩; cases he; exact ⟨.values [], ⟨hg, rfl, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨hg, rfl, rfl⟩, rfl⟩; exact ⟨hg, rfl, rfl⟩
  have hl : Lookup oneReplies 3 := by
    apply lookup_of_after
    intro k p s q t hp hr hk
    rcases hr with ⟨_, _, rfl⟩
    have hf := updating_history_funcs emptyReply (segment_mono (fun _ _ _ h => h.2) hp)
    change s.funcs[0]? = _
    rw [hf]; rfl
  have hp : History oneReplies 3 2 [] (bump (store 3)) := .values .initial ⟨rfl, rfl, rfl⟩
  exact (entry_terminal_cases ha hl _).mpr (.inl
    ⟨1, [], _, hp, rfl, (fun q t h => by cases h.1), (fun h => by cases h.1)⟩)

-- Local finite cleanup can accept deletion AFTER THE FINAL reply. No adapter claim.
def deleteReplies : Replies := fun _ r t => r = .values [] ∧ t = {}
def deleteHost : HostSemantics Unit := fun _ _ args out => args = [] ∧ out = .returned {} (.values [])
example : Entry.Finishes .spec deleteHost (entry 1) (done {} (.values [])) (.values []) := by
  have ha : Adequate deleteHost deleteReplies 1 := by
    intro k p s hp t r
    constructor
    · rintro ⟨_, he⟩; cases he; exact ⟨.values [], ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  have hl : Lookup deleteReplies 1 := by
    apply lookup_of_after
    intro k p s q t hp hr hk
    have hb := segment_remaining_le hp
    omega
  have hp : History deleteReplies 1 0 [] {} := .values .initial ⟨rfl, rfl⟩
  exact (finishes_iff ha hl _ _).mpr ⟨{}, .values [], .values hp, rfl, rfl, rfl⟩
example : ¬ Lookup deleteReplies 2 := by
  intro hl
  have hp : History deleteReplies 2 1 [] {} := .values .initial ⟨rfl, rfl⟩
  have hf := hl 0 [] {} hp
  cases hf

-- Explicit host divergence produces a real self-step, so is NOT absence/blocking.
example : Step .spec (fun _ _ _ out => out = .diverged)
    (parked 2 [] (store 3)) (parked 2 [] (store 3)) :=
  SequentialRaw.host_continuation_div (store 3) [] (calls 2) rfl rfl

#print axioms valid
#print axioms imports
#print axioms prepare_exact
#print axioms bounds
#print axioms allocation
#print axioms instantiate_inv
#print axioms exists_entry
#print axioms call_continuation_step
#print axioms continuation_values
#print axioms continuation_trap
#print axioms segment_remaining_le
#print axioms segment_mono
#print axioms segment_trans
#print axioms segment_continuation
#print axioms lookup_of_after
#print axioms history_reached
#print axioms body_call_inv
#print axioms parked_step_iff
#print axioms trapped_descent
#print axioms trapped_inv
#print axioms trapped_cleanup
#print axioms next
#print axioms reachable
#print axioms outcome_frame
#print axioms outcome_trace
#print axioms body_finishes_iff
#print axioms start_successor
#print axioms invoke_successor
#print axioms entry_prefix
#print axioms entry_steps_iff
#print axioms finishes_iff
#print axioms instantiated_finishes_iff
#print axioms projected_finishes_iff
#print axioms parked_terminal_iff
#print axioms frame_terminal_iff
#print axioms entry_terminal_cases
#print axioms blocked_iff
#print axioms instantiated_terminal_cases
#print axioms instantiated_blocked_iff
#print axioms updating_adequate
#print axioms updating_history_funcs
#print axioms updating_lookup
#print axioms count_segment
#print axioms count_history
#print axioms count_finish
#print axioms count_globals
#print axioms three_second_seen
#print axioms three_third_seen
#print axioms three_numeric_blocked
#print axioms word_history_length
#print axioms word_no_finish
#print axioms third_trap_finish
end Silmaril.Wasm.V1.SOS.CallSequence.Tests
