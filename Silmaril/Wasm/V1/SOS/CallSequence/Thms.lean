module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceAdmission
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceContinuation
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceExit
import Silmaril.Proofs.Wasm.V1.SOS.CallSequence
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceEntry
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceTerminal
import Silmaril.Proofs.Wasm.V1.SOS.CallSequenceWitness

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {R : Replies} {n : Nat}

theorem valid (n : Nat) : V1.Validation.ModuleValid (sourceModule n) := Proofs.valid n

theorem imports (n : Nat) : V1.Execution.ImportsMatch HostTransport.nativeStore (sourceModule n) [.func ⟨0⟩] := Proofs.imports n

theorem prepare_exact (n : Nat) : V1.Execution.prepare? HostTransport.nativeStore (sourceModule n) [.func ⟨0⟩] = some (prepared n) := Proofs.prepare_exact n

theorem bounds (n : Nat) : Silmaril.Wasm.Lime1.Execution.InstantiationBounds HostTransport.limeStore (sourceModule n).toLime := Proofs.bounds n

theorem allocation (n : Nat) : allocModule? HostTransport.coreStore (source n) [.func 0] [] [] [] = some (store n, frame.module) := Proofs.allocation n

theorem instantiate_inv (n : Nat) {c : Silmaril.Wasm.Execution.Core.Config Unit}
    (h : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) : c = entry n := Proofs.instantiate_inv n h

theorem exists_entry (n : Nat) (host : Silmaril.Wasm.Execution.Core.HostSemantics Unit) : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] (entry n) := Proofs.exists_entry n host

theorem call_continuation_step (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) :
    Step .spec host (wrap s (vals p ++ call :: tail)) (wrap s (vals p ++ (invoke ++ tail))) := Proofs.call_continuation_step s p tail hf

theorem continuation_values (s t : Store Unit) (p q : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction)
    (hh : host () s [] (.returned t (.values (coreValues q)))) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call :: tail))
      (wrap t (vals (coreValues (p ++ q)) ++ tail)) := Proofs.continuation_values s t p q tail hf hh

theorem continuation_trap (s t : Store Unit) (p : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction)
    (hh : host () s [] (.returned t .trap)) :
    Steps .spec host (wrap s (vals (coreValues p) ++ call :: tail)) (trapped (coreValues p) tail t) := Proofs.continuation_trap s t p tail hf hh

theorem segment_remaining_le {R : Replies} {a b : Nat} {p q : Values} {s t : Store Unit}
    (h : Segment R a p s b q t) : b ≤ a := Proofs.segment_remaining_le h

theorem segment_mono {R S : Replies} (hRS : ∀ s r t, R s r t → S s r t)
    {a b : Nat} {p q : Values} {s t : Store Unit} (h : Segment R a p s b q t) : Segment S a p s b q t := Proofs.segment_mono hRS h

theorem segment_trans {R : Replies} {a b c : Nat} {p q r : Values} {s t u : Store Unit}
    (h₁ : Segment R a p s b q t) (h₂ : Segment R b q t c r u) : Segment R a p s c r u := Proofs.segment_trans h₁ h₂

theorem segment_continuation {R : Replies} {n a b : Nat} {p q : Values} {s t : Store Unit}
    (ha : Adequate host R n) (hl : Lookup R n) (history : History R n a p s)
    (segment : Segment R a p s b q t) : Steps .spec host (body a p s) (body b q t) := Proofs.segment_continuation ha hl history segment

theorem lookup_of_after {R : Replies} {n : Nat} (h : LookupAfter R n) : Lookup R n := Proofs.lookup_of_after h

theorem history_reached {R : Replies} {n k : Nat} {p : Values} {s : Store Unit}
    (ha : Adequate host R n) (hl : Lookup R n) (hh : History R n k p s) :
    Steps .spec host (body n [] (store n)) (body k p s) := Proofs.history_reached ha hl hh

theorem body_call_inv (k : Nat) (p : Values) (s : Store Unit)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) {d : Config Unit}
    (h : Step .spec host (body (k + 1) p s) d) : d = parked k p s := Proofs.body_call_inv k p s hf h

theorem parked_step_iff {R : Replies} {n : Nat} (ha : Adequate host R n) (hl : Lookup R n)
    (k : Nat) (p : Values) (s : Store Unit) (hp : History R n (k + 1) p s) (d : Config Unit) :
    Step .spec host (parked k p s) d ↔
      (∃ q t, R s (.values q) t ∧ d = body k (p ++ q) t) ∨
      (∃ t, R s .trap t ∧ d = trapped (coreValues p) (calls k) t) ∨
      (host () s [] .diverged ∧ d = parked k p s) := Proofs.parked_step_iff ha hl k p s hp d

theorem trapped_descent (w : List Val) (tail : List Admin) (t : Store Unit) {d : Config Unit}
    (h : Step .spec host (trapped w tail t) d) :
    (∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = trapped u rest t) ∨
      (w = [] ∧ tail = [] ∧ d = resultFrame t .trap) := Proofs.trapped_descent w tail t h

theorem trapped_inv (w : List Val) (tail : List Admin) (t : Store Unit) {d : Config Unit}
    (h : Step .spec host (trapped w tail t) d) :
    (∃ u rest, d = trapped u rest t) ∨ (w = [] ∧ tail = [] ∧ d = resultFrame t .trap) := Proofs.trapped_inv w tail t h

theorem trapped_cleanup (w : List Val) (tail : List Admin) (t : Store Unit) :
    Steps .spec host (trapped w tail t) (done t .trap) := Proofs.trapped_cleanup w tail t

theorem next (ha : Adequate host R n) (hl : Lookup R n) {a : Control} {d : Config Unit}
    (hp : Admitted R n a) (hs : Step .spec host (config a) d) :
    ∃ b, d = config b ∧ Admitted R n b := Proofs.next ha hl hp hs

theorem reachable (ha : Adequate host R n) (hl : Lookup R n) {d : Config Unit}
    (hs : Steps .spec host (body n [] (store n)) d) : ∃ a, d = config a ∧ Admitted R n a := Proofs.reachable ha hl hs

theorem outcome_frame (ha : Adequate host R n) (hl : Lookup R n) {t : Store Unit} {r : NativeResult}
    (hr : Outcome R n t r) : Steps .spec host (body n [] (store n)) (resultFrame t r) := Proofs.outcome_frame ha hl hr

theorem outcome_trace (ha : Adequate host R n) (hl : Lookup R n) {t : Store Unit} {r : NativeResult}
    (hr : Outcome R n t r) (hv : CallerStart.VoidResult r) :
    Steps .spec host (body n [] (store n)) (done t r) := Proofs.outcome_trace ha hl hr hv

theorem body_finishes_iff (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (body n [] (store n)) d res ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := Proofs.body_finishes_iff ha hl d res

theorem start_successor (n : Nat) {d : Config Unit} (h : Step .spec host (entry n) d) :
    d = invocation n := Proofs.start_inv n h

theorem invoke_successor (n : Nat) {d : Config Unit} (h : Step .spec host (invocation n) d) :
    d = body n [] (store n) := Proofs.invoke_inv n h

theorem entry_prefix (n : Nat) (host : HostSemantics Unit) :
    Steps .spec host (entry n) (body n [] (store n)) := Proofs.entry_prefix n host

theorem entry_steps_iff (n : Nat) (d : Config Unit) : Steps .spec host (entry n) d ↔
    d = entry n ∨ d = invocation n ∨ Steps .spec host (body n [] (store n)) d := Proofs.entry_steps_iff n d

theorem finishes_iff (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (entry n) d res ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := Proofs.finishes_iff ha hl d res

theorem instantiated_finishes_iff (ha : Adequate host R n) (hl : Lookup R n) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore := Proofs.instantiated_finishes_iff ha hl hc d res

theorem projected_finishes_iff (ha : Adequate host R n) (hl : Lookup R n) {X : Type}
    (project : Store Unit → X) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ res = r.toCore ∧ project t = x := Proofs.projected_finishes_iff ha hl project hc x res

theorem parked_terminal_iff (ha : Adequate host R n) (hl : Lookup R n)
    {k : Nat} {p : Values} {s : Store Unit} (hp : History R n (k + 1) p s) :
    Terminal host (parked k p s) ↔ (∀ q t, ¬ R s q t) ∧ ¬ host () s [] .diverged := Proofs.parked_terminal_iff ha hl hp

theorem frame_terminal_iff (t : Store Unit) (r : NativeResult) :
    Terminal host (resultFrame t r) ↔ ¬ CallerStart.VoidResult r := Proofs.frame_terminal_iff t r

theorem entry_terminal_cases (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) :
    (Steps .spec host (entry n) d ∧ Terminal host d) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d ∨ Finished R n d := Proofs.entry_terminal_cases ha hl d

theorem blocked_iff (ha : Adequate host R n) (hl : Lookup R n) (d : Config Unit) :
    (Steps .spec host (entry n) d ∧ Terminal host d ∧ ∀ res : Result, d.code ≠ res.toAdmin) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d := Proofs.blocked_iff ha hl d

theorem instantiated_terminal_cases (ha : Adequate host R n) (hl : Lookup R n) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (d : Config Unit) :
    (Steps .spec host c d ∧ Terminal host d) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d ∨ Finished R n d := Proofs.instantiated_terminal_cases ha hl hc d

theorem instantiated_blocked_iff (ha : Adequate host R n) (hl : Lookup R n) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (d : Config Unit) :
    (Steps .spec host c d ∧ Terminal host d ∧ ∀ res : Result, d.code ≠ res.toAdmin) ↔
      HostBlocked host R n d ∨ ArityBlocked R n d := Proofs.instantiated_blocked_iff ha hl hc d

theorem updating_adequate (reply : Store Unit → NativeResult) (n : Nat) :
    Adequate (updatingHost reply) (updatingReplies reply) n := Proofs.updating_adequate reply n

theorem updating_history_funcs (reply : Store Unit → NativeResult) {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies reply) n k p s) : s.funcs = (store n).funcs := Proofs.updating_history_funcs reply h

theorem updating_lookup (reply : Store Unit → NativeResult) (n : Nat) : Lookup (updatingReplies reply) n := Proofs.updating_lookup reply n

theorem count_segment (i k : Nat) (p : Values) (s : Store Unit) :
    Segment (updatingReplies emptyReply) (k + i) p s k p ((bump^[i]) s) := Proofs.count_segment i k p s

theorem count_history (n : Nat) : History (updatingReplies emptyReply) n 0 [] ((bump^[n]) (store n)) := Proofs.count_history n

theorem count_finish (n : Nat) :
    Entry.Finishes .spec (updatingHost emptyReply) (entry n) (done ((bump^[n]) (store n)) (.values [])) (.values []) := Proofs.count_finish n

theorem count_globals (n : Nat) : ((bump^[n]) (store n)).globals = List.replicate n HostMutation.global.toCore := Proofs.count_globals n

theorem three_second_seen : Steps .spec (updatingHost wordReply) (entry 3)
    (parked 1 [.int .i32 7] (bump (store 3))) := Proofs.three_second_seen

theorem three_third_seen : Steps .spec (updatingHost wordReply) (entry 3)
    (parked 0 [.int .i32 7, .int .i32 8] (bump (bump (store 3)))) := Proofs.three_third_seen

theorem three_numeric_blocked :
    Steps .spec (updatingHost wordReply) (entry 3)
      (resultFrame (bump (bump (bump (store 3)))) (.values [.int .i32 7, .int .i32 8, .int .i32 9])) ∧
    Terminal (updatingHost wordReply)
      (resultFrame (bump (bump (bump (store 3)))) (.values [.int .i32 7, .int .i32 8, .int .i32 9])) := Proofs.three_numeric_blocked

theorem word_history_length {n k : Nat} {p : Values} {s : Store Unit}
    (h : History (updatingReplies wordReply) n k p s) : p.length + k = n := Proofs.word_history_length h

theorem word_no_finish (n : Nat) (hn : 0 < n) (d : Config Unit) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) (entry n) d res := Proofs.word_no_finish n hn d res

theorem third_trap_finish (k : Nat) :
    Entry.Finishes .spec (updatingHost thirdTrapReply) (entry (k + 3))
      (done (bump (bump (bump (store (k + 3))))) .trap) .trap := Proofs.third_trap_finish k

end Silmaril.Wasm.V1.SOS.CallSequence
