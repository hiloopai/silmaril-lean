module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule
open Silmaril.Wasm.Execution.Core

-- Source body grounding, NOT equality of the two-import metadata with old one-import stores.
example : function [] = NopFamily.function 0 := rfl
example : function [false] = CallerStart.function := rfl
example : (sourceModule mixed).start = some ⟨2⟩ := rfl
example : (sourceModule mixed).imports.length = 2 := rfl
example : (function mixed).body = [.call ⟨0⟩, .call ⟨1⟩, .call ⟨0⟩] := rfl
example : hostFunction false ≠ hostFunction true := by
  intro h
  have hc := congrArg FuncInst.code h
  cases hc

example (schedule : List Bool) : V1.Validation.ModuleValid (sourceModule schedule) := valid schedule
example (schedule : List Bool) : V1.Execution.prepare? input (sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] = some (prepared schedule) := prepare_exact schedule
example (host : HostSemantics Bool) :
    Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source mixed) [.func 0, .func 1] (entry mixed) := exists_entry mixed host
example (host : HostSemantics Bool) :
    Entry.Finishes .spec host (entry []) (done (store []) (.values [])) (.values []) := zero_finish host
example : Entry.Finishes .spec (updatingHost emptyReply) (entry [false])
    (done (bump false (store [false])) (.values [])) (.values []) := count_finish [false]
example : Entry.Finishes .spec (updatingHost emptyReply) (entry mixed)
    (done (bump false (bump true (bump false (store mixed)))) (.values [])) (.values []) := count_finish mixed
example : (mixed.foldl (fun s b => bump b s) (store mixed)).globals = [global false, global true, global false] := count_globals mixed
example : global false ≠ global true := by decide

example : Steps .spec (updatingHost wordReply) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) := mixed_second_seen
example : (bump false (store mixed)).globals = [global false] ∧
    updatingHost wordReply true (bump false (store mixed)) []
      (.returned (bump true (bump false (store mixed))) (.values (coreValues [.int .i32 101]))) := mixed_second_reply
example (d : Config Bool) (r : Result) : ¬ Entry.Finishes .spec (updatingHost wordReply) (entry mixed) d r := word_no_finish mixed (by decide) d r
example : Entry.Finishes .spec (updatingHost rightTrapReply) (entry mixed)
    (done (bump true (bump false (store mixed))) .trap) .trap := mixed_trap_finish
example : (bump true (bump false (store mixed))).globals = [global false, global true] := rfl

-- Arbitrary-tail order/empty later reply: no fixed-n phase table or synthetic runner.
example (b : Bool) (host : HostSemantics Bool) (s t : Store Bool) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b))
    (hr : host b s [] (.returned t (.values []))) :
    Steps .spec host (wrap s (vals (coreValues [.int .i32 7]) ++ call b :: tail))
      (wrap t (vals (coreValues [.int .i32 7]) ++ tail)) := continuation_values b s t _ [] tail hf hr

-- Actual D self-step is not terminal, even if there is no finite reply.
example : ¬ Terminal (fun _ _ _ out => out = .diverged) (parked true [] [] (store [true])) := by
  intro h
  exact h _ (SequentialRaw.generic_host_div (store [true]) frame [] [] 1 true rfl rfl)

-- No returned outcome AND no D self-step really is host blocking.
example : Terminal (fun _ _ _ _ => False) (parked false [] [] (store [false])) := by
  intro d hs
  rcases SequentialRaw.generic_host_inv (store [false]) frame [] [] 0 false rfl hs with ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> exact h.elim

-- A real mixed trace corrupts slot0 while1 is next, restores0/removes1,
-- then deletes all functions after the final reply. Not adapter compatibility.
example : Entry.Finishes .spec switchHost (entry mixed)
    (done (switchStore false (switchStore true (switchStore false (store mixed)))) (.values [])) (.values []) := switched_mixed_finish
example : (switchStore false (store mixed)).funcs[0]? ≠ some (hostFunction false) := switched_next_not_all.2.1
example : (switchStore true (switchStore false (store mixed))).funcs[1]? = none := switched_next_not_all.2.2.2.1

#print axioms calls_typed
#print axioms valid
#print axioms imports
#print axioms prepare_exact
#print axioms bounds
#print axioms allocation
#print axioms instantiate_inv
#print axioms exists_entry
#print axioms module_lookup
#print axioms call_continuation_step
#print axioms continuation_values
#print axioms continuation_trap
#print axioms segment_trans
#print axioms segment_suffix
#print axioms segment_continuation
#print axioms lookup_of_after
#print axioms history_reached
#print axioms body_call_inv
#print axioms parked_step_iff
#print axioms frame_step_iff
#print axioms trapped_to_frame
#print axioms reachable
#print axioms outcome_frame
#print axioms outcome_trace
#print axioms body_finishes_iff
#print axioms function_code
#print axioms start_step
#print axioms start_inv
#print axioms invoke_step
#print axioms invoke_inv
#print axioms entry_prefix
#print axioms entry_steps_iff
#print axioms finishes_iff
#print axioms instantiated_finishes_iff
#print axioms projected_finishes_iff
#print axioms zero_finish
#print axioms updating_adequate
#print axioms updating_history_funcs
#print axioms updating_lookup
#print axioms count_segment
#print axioms count_history
#print axioms count_finish
#print axioms count_globals
#print axioms mixed_second_seen
#print axioms mixed_second_reply
#print axioms mixed_word_history
#print axioms frame_terminal_iff
#print axioms mixed_word_frame
#print axioms word_history_length
#print axioms word_no_finish
#print axioms mixed_trap_finish
#print axioms parked_terminal_iff
#print axioms switched_mixed_finish
#print axioms switched_next_not_all
#print axioms body_nil_inv
#print axioms trapped_descent
#print axioms trap_code_descent_generic
#print axioms trap_exit
end Silmaril.Wasm.V1.SOS.CallSchedule
