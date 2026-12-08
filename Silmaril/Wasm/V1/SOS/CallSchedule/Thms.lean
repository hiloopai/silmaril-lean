module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleAdmission
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleExit
import Silmaril.Proofs.Wasm.V1.SOS.CallSchedule
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleEntry
import Silmaril.Proofs.Wasm.V1.SOS.CallScheduleWitness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule
open Silmaril.Wasm.Execution
open Silmaril.Wasm.V1.Validation (Context ExprType ModuleValid)
open Silmaril.Wasm.V1.Execution (ImportsMatch prepare?)
open Silmaril.Wasm.Execution.Core
variable {host : Core.HostSemantics Bool} {R : Replies} {schedule : List Bool}

theorem calls_typed (schedule : List Bool) (C : Context)
    (hf : ∀ b, C.funcs[(index b).toNat]? = some ⟨[], []⟩) :
    ExprType C (schedule.map (fun b => .call (index b))) [] [] :=
  Proofs.calls_typed schedule C hf

theorem valid (schedule : List Bool) : ModuleValid (sourceModule schedule) :=
  Proofs.valid schedule

theorem imports (schedule : List Bool) : ImportsMatch input (sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] :=
  Proofs.imports schedule

theorem prepare_exact (schedule : List Bool) : prepare? input (sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] = some (prepared schedule) :=
  Proofs.prepare_exact schedule

theorem bounds (schedule : List Bool) : Silmaril.Wasm.Lime1.Execution.InstantiationBounds
    (input.mapCode V1.Func.toLime) (sourceModule schedule).toLime :=
  Proofs.bounds schedule

theorem allocation (schedule : List Bool) : allocModule? (input.mapCode V1.Func.toLime).toCore
    (source schedule) [.func 0, .func 1] [] [] [] = some (store schedule, frame.module) :=
  Proofs.allocation schedule

theorem instantiate_inv (schedule : List Bool) {c : Core.Config Bool}
    (h : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) : c = entry schedule :=
  Proofs.instantiate_inv schedule h

theorem exists_entry (schedule : List Bool) (host : Core.HostSemantics Bool) :
    Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] (entry schedule) :=
  Proofs.exists_entry schedule host

theorem module_lookup (b : Bool) : frame.module.funcs[(index b).toNat]? = some (slot b) :=
  Proofs.module_lookup b

theorem call_continuation_step (b : Bool) (s : Store Bool) (p : List Val) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b)) :
    Step .spec host (wrap s (vals p ++ call b :: tail)) (wrap s (vals p ++ (invoke b ++ tail))) :=
  Proofs.call_continuation_step b s p tail hf

theorem continuation_values (b : Bool) (s t : Store Bool) (p q : Values) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b))
    (hh : host b s [] (.returned t (.values (coreValues q)))) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call b :: tail))
      (wrap t (vals (coreValues (p ++ q)) ++ tail)) :=
  Proofs.continuation_values b s t p q tail hf hh

theorem continuation_trap (b : Bool) (s t : Store Bool) (p : Values) (tail : List Admin)
    (hf : s.funcs[slot b]? = some (hostFunction b)) (hh : host b s [] (.returned t .trap)) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call b :: tail)) (trapped (coreValues p) tail t) :=
  Proofs.continuation_trap b s t p tail hf hh

theorem segment_trans {R : Replies} {a b c : List Bool} {p q r : Values} {s t u : Store Bool}
    (h₁ : Segment R a p s b q t) (h₂ : Segment R b q t c r u) : Segment R a p s c r u :=
  Proofs.segment_trans h₁ h₂

theorem segment_suffix {R : Replies} {a b : List Bool} {p q : Values} {s t : Store Bool}
    (h : Segment R a p s b q t) : b.IsSuffix a :=
  Proofs.segment_suffix h

theorem segment_continuation {R : Replies} {schedule a b : List Bool} {p q : Values} {s t : Store Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule) (history : History R schedule a p s)
    (segment : Segment R a p s b q t) : Steps .spec host (body a p s) (body b q t) :=
  Proofs.segment_continuation ha hl history segment

theorem lookup_of_after {R : Replies} {schedule : List Bool} (h : LookupAfter R schedule) : Lookup R schedule :=
  Proofs.lookup_of_after h

theorem history_reached {R : Replies} {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule) (hh : History R schedule remaining p s) :
    Steps .spec host (body schedule [] (store schedule)) (body remaining p s) :=
  Proofs.history_reached ha hl hh

theorem body_call_inv (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool)
    (hf : s.funcs[slot b]? = some (hostFunction b)) {d : Config Bool}
    (h : Step .spec host (body (b :: remaining) p s) d) : d = parked b remaining p s :=
  Proofs.body_call_inv b remaining p s hf h

theorem parked_step_iff {R : Replies} {schedule : List Bool} (ha : Adequate host R schedule) (hl : Lookup R schedule)
    (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool) (hp : History R schedule (b :: remaining) p s) (d : Config Bool) :
    Step .spec host (parked b remaining p s) d ↔
      (∃ q t, R b s (.values q) t ∧ d = body remaining (p ++ q) t) ∨
      (∃ t, R b s .trap t ∧ d = trapped (coreValues p) (calls remaining) t) ∨
      (host b s [] .diverged ∧ d = parked b remaining p s) :=
  Proofs.parked_step_iff ha hl b remaining p s hp d

theorem frame_step_iff (s : Store Bool) (r : NativeResult) (d : Config Bool) :
    Step .spec host (resultFrame s r) d ↔ CallerStart.VoidResult r ∧ d = done s r :=
  Proofs.frame_step_iff s r d

theorem trapped_to_frame (w : List Val) (tail : List Admin) (s : Store Bool) :
    Steps .spec host (trapped w tail s) (resultFrame s .trap) :=
  Proofs.trapped_to_frame w tail s

theorem reachable (ha : Adequate host R schedule) (hl : Lookup R schedule) {d : Config Bool}
    (hs : Steps .spec host (body schedule [] (store schedule)) d) : ∃ a, d = config a ∧ Admitted R schedule a :=
  Proofs.reachable ha hl hs

theorem outcome_frame (ha : Adequate host R schedule) (hl : Lookup R schedule) {t : Store Bool} {r : NativeResult}
    (hr : Outcome R schedule t r) : Steps .spec host (body schedule [] (store schedule)) (resultFrame t r) :=
  Proofs.outcome_frame ha hl hr

theorem outcome_trace (ha : Adequate host R schedule) (hl : Lookup R schedule) {t : Store Bool} {r : NativeResult}
    (hr : Outcome R schedule t r) (hv : CallerStart.VoidResult r) :
    Steps .spec host (body schedule [] (store schedule)) (done t r) :=
  Proofs.outcome_trace ha hl hr hv

theorem body_finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (d : Config Bool) (res : Result) :
    Entry.Finishes .spec host (body schedule [] (store schedule)) d res ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore :=
  Proofs.body_finishes_iff ha hl d res

theorem function_code (schedule : List Bool) :
    (function schedule).toCore = ⟨⟨0⟩, [], schedule.map (fun b => .call (index b))⟩ :=
  Proofs.function_code schedule

theorem start_step (schedule : List Bool) (host : HostSemantics Bool) : Step .spec host (entry schedule) (invocation schedule) :=
  Proofs.start_step schedule host

theorem start_inv (schedule : List Bool) {d : Config Bool} (h : Step .spec host (entry schedule) d) : d = invocation schedule :=
  Proofs.start_inv schedule h

theorem invoke_step (schedule : List Bool) (host : HostSemantics Bool) :
    Step .spec host (invocation schedule) (body schedule [] (store schedule)) :=
  Proofs.invoke_step schedule host

theorem invoke_inv (schedule : List Bool) {d : Config Bool} (h : Step .spec host (invocation schedule) d) :
    d = body schedule [] (store schedule) :=
  Proofs.invoke_inv schedule h

theorem entry_prefix (schedule : List Bool) (host : HostSemantics Bool) :
    Steps .spec host (entry schedule) (body schedule [] (store schedule)) :=
  Proofs.entry_prefix schedule host

theorem entry_steps_iff (schedule : List Bool) (d : Config Bool) : Steps .spec host (entry schedule) d ↔
    d = entry schedule ∨ d = invocation schedule ∨ Steps .spec host (body schedule [] (store schedule)) d :=
  Proofs.entry_steps_iff schedule d

theorem finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (d : Config Bool) (res : Result) :
    Entry.Finishes .spec host (entry schedule) d res ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore :=
  Proofs.finishes_iff ha hl d res

theorem instantiated_finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) {c : Config Bool}
    (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c)
    (d : Config Bool) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore :=
  Proofs.instantiated_finishes_iff ha hl hc d res

theorem projected_finishes_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) {X : Type}
    (project : Store Bool → X) {c : Config Bool}
    (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c)
    (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ res = r.toCore ∧ project t = x :=
  Proofs.projected_finishes_iff ha hl project hc x res

theorem zero_finish (host : HostSemantics Bool) :
    Entry.Finishes .spec host (entry []) (done (store []) (.values [])) (.values []) :=
  Proofs.zero_finish host

theorem updating_adequate (reply : Bool → Store Bool → NativeResult) (schedule : List Bool) :
    Adequate (updatingHost reply) (updatingReplies reply) schedule :=
  Proofs.updating_adequate reply schedule

theorem updating_history_funcs (reply : Bool → Store Bool → NativeResult)
    {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies reply) schedule remaining p s) : s.funcs = (store schedule).funcs :=
  Proofs.updating_history_funcs reply h

theorem updating_lookup (reply : Bool → Store Bool → NativeResult) (schedule : List Bool) :
    Lookup (updatingReplies reply) schedule :=
  Proofs.updating_lookup reply schedule

theorem count_segment (part remaining : List Bool) (p : Values) (s : Store Bool) :
    Segment (updatingReplies emptyReply) (part ++ remaining) p s remaining p
      (part.foldl (fun s b => bump b s) s) :=
  Proofs.count_segment part remaining p s

theorem count_history (schedule : List Bool) : History (updatingReplies emptyReply) schedule [] []
    (schedule.foldl (fun s b => bump b s) (store schedule)) :=
  Proofs.count_history schedule

theorem count_finish (schedule : List Bool) :
    Entry.Finishes .spec (updatingHost emptyReply) (entry schedule)
      (done (schedule.foldl (fun s b => bump b s) (store schedule)) (.values [])) (.values []) :=
  Proofs.count_finish schedule

theorem count_globals (schedule : List Bool) :
    (schedule.foldl (fun s b => bump b s) (store schedule)).globals = schedule.map global :=
  Proofs.count_globals schedule

theorem mixed_second_seen : Steps .spec (updatingHost wordReply) (entry mixed)
    (parked true [false] [.int .i32 7] (bump false (store mixed))) :=
  Proofs.mixed_second_seen

theorem mixed_second_reply :
    (bump false (store mixed)).globals = [global false] ∧
    updatingHost wordReply true (bump false (store mixed)) []
      (.returned (bump true (bump false (store mixed))) (.values (coreValues [.int .i32 101]))) :=
  Proofs.mixed_second_reply

theorem mixed_word_history : History (updatingReplies wordReply) mixed []
    [.int .i32 7, .int .i32 101, .int .i32 9] (bump false (bump true (bump false (store mixed)))) :=
  Proofs.mixed_word_history

theorem frame_terminal_iff (host : HostSemantics Bool) (s : Store Bool) (r : NativeResult) :
    Terminal host (resultFrame s r) ↔ ¬ CallerStart.VoidResult r :=
  Proofs.frame_terminal_iff host s r

theorem mixed_word_frame : Steps .spec (updatingHost wordReply) (entry mixed)
    (resultFrame (bump false (bump true (bump false (store mixed)))) (.values [.int .i32 7, .int .i32 101, .int .i32 9])) ∧
    Terminal (updatingHost wordReply)
    (resultFrame (bump false (bump true (bump false (store mixed)))) (.values [.int .i32 7, .int .i32 101, .int .i32 9])) :=
  Proofs.mixed_word_frame

theorem word_history_length {schedule remaining : List Bool} {p : Values} {s : Store Bool}
    (h : History (updatingReplies wordReply) schedule remaining p s) : p.length + remaining.length = schedule.length :=
  Proofs.word_history_length h

theorem word_no_finish (schedule : List Bool) (hne : schedule ≠ []) (d : Config Bool) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) (entry schedule) d res :=
  Proofs.word_no_finish schedule hne d res

theorem mixed_trap_finish : Entry.Finishes .spec (updatingHost rightTrapReply) (entry mixed)
    (done (bump true (bump false (store mixed))) .trap) .trap :=
  Proofs.mixed_trap_finish

theorem parked_terminal_iff {host : HostSemantics Bool} {R : Replies} {schedule : List Bool}
    (ha : Adequate host R schedule) (hl : Lookup R schedule)
    (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool) (hp : History R schedule (b :: remaining) p s) :
    Terminal host (parked b remaining p s) ↔ (∀ r t, ¬ R b s r t) ∧ ¬ host b s [] .diverged :=
  Proofs.parked_terminal_iff ha hl b remaining p s hp

theorem switched_mixed_finish : Entry.Finishes .spec switchHost (entry mixed)
    (done (switchStore false (switchStore true (switchStore false (store mixed)))) (.values [])) (.values []) :=
  Proofs.switched_mixed_finish

theorem switched_next_not_all :
    (switchStore false (store mixed)).funcs[1]? = some (hostFunction true) ∧
    (switchStore false (store mixed)).funcs[0]? ≠ some (hostFunction false) ∧
    (switchStore true (switchStore false (store mixed))).funcs[0]? = some (hostFunction false) ∧
    (switchStore true (switchStore false (store mixed))).funcs[1]? = none ∧
    (switchStore false (switchStore true (switchStore false (store mixed)))).funcs = [] :=
  Proofs.switched_next_not_all

theorem body_nil_inv (p : Values) (s : Store Bool) {d : Config Bool}
    (h : Step .spec host (body [] p s) d) : d = resultFrame s (.values p) :=
  Proofs.body_nil_inv p s h

theorem trapped_descent (w : List Val) (tail : List Admin) (s : Store Bool) {d : Config Bool}
    (h : Step .spec host (trapped w tail s) d) :
    (∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = trapped u rest s) ∨ d = resultFrame s .trap :=
  Proofs.trapped_descent w tail s h
theorem trap_code_descent_generic {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    (w : List Val) (tail : List Admin) {d : Config H}
    (h : Step .spec host ⟨s, f, vals w ++ .trap :: tail⟩ d) :
    ∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = ⟨s, f, vals u ++ .trap :: rest⟩ :=
  Proofs.trap_code_descent_generic w tail h

theorem trap_exit (w : List Val) (tail : List Admin) {out : List Admin}
    (h : LabelExit 0 [] (vals w ++ .trap :: tail) out) : out = [.trap] :=
  Proofs.trap_exit w tail h
end Silmaril.Wasm.V1.SOS.CallSchedule
