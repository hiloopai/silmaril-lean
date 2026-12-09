module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Classification
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite.Witness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite
section
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}


theorem start_lookup (hk : Bound k) : (frame k).module.funcs[(startIndex hk).toNat]? = some k :=
  Proofs.start_lookup hk

theorem start_inv {d : Config (Fin k)} (h : Step .spec host (entry hk schedule) d) : d = invocation hk schedule :=
  Proofs.start_inv h

theorem invoke_inv {d : Config (Fin k)} (h : Step .spec host (invocation hk schedule) d) :
    d = body hk schedule [] (store hk schedule) :=
  Proofs.invoke_inv h

theorem body_call_inv (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : Store (Fin k))
    (hf : s.funcs[i.val]? = some (hostFunction i)) {d : Config (Fin k)}
    (h : Step .spec host (body hk (i :: remaining) p s) d) : d = parked hk i remaining p s :=
  Proofs.body_call_inv i remaining p s hf h

theorem parked_step_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : Store (Fin k))
    (hp : History R hk schedule (i :: remaining) p s) (d : Config (Fin k)) :
    Step .spec host (parked hk i remaining p s) d ↔
      (∃ q t, R i s (.values q) t ∧ d = body hk remaining (p ++ q) t) ∨
      (∃ t, R i s .trap t ∧ d = trapped (CallSchedule.coreValues p) (calls hk remaining) t) ∨
      (host i s [] .diverged ∧ d = parked hk i remaining p s) :=
  Proofs.parked_step_iff ha hl i remaining p s hp d

theorem body_nil_inv (p : Values) (s : Store (Fin k)) {d : Config (Fin k)}
    (h : Step .spec host (body hk [] p s) d) : d = resultFrame s (.values p) :=
  Proofs.body_nil_inv p s h

theorem frame_step_iff (s : Store (Fin k)) (r : NativeResult) (d : Config (Fin k)) :
    Step .spec host (resultFrame s r) d ↔ CallerStart.VoidResult r ∧ d = done s r :=
  Proofs.frame_step_iff s r d

theorem trapped_descent (w : List Val) (tail : List Admin) (s : Store (Fin k)) {d : Config (Fin k)}
    (h : Step .spec host (trapped w tail s) d) :
    (∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = trapped u rest s) ∨ d = resultFrame s .trap :=
  Proofs.trapped_descent w tail s h

end
section
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}


theorem next (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {a : Control k} {d : Config (Fin k)}
    (hp : Admitted R hk schedule a) (hs : Step .spec host (config hk schedule a) d) :
    ∃ b, d = config hk schedule b ∧ Admitted R hk schedule b :=
  Proofs.next ha hl hp hs

theorem reachable (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : Config (Fin k)}
    (hs : Steps .spec host (entry hk schedule) d) : ∃ a, d = config hk schedule a ∧ Admitted R hk schedule a :=
  Proofs.reachable ha hl hs

theorem step_not_result {c d : Config (Fin k)} (hs : Step .spec host c d) (res : Result) : c.code ≠ res.toAdmin :=
  Proofs.step_not_result hs res

theorem result_control {a : Control k} {res : Result} (hc : (config hk schedule a).code = res.toAdmin) :
    ∃ t r, a = .done t r ∧ res = r.toCore :=
  Proofs.result_control hc

theorem finishes_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec host (entry hk schedule) d res ↔
      ∃ t r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore :=
  Proofs.finishes_iff ha hl d res

theorem admitted_reachable (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c d : Config (Fin k)} (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (hs : Steps .spec host c d) :
    ∃ a, d = config hk schedule a ∧ Admitted R hk schedule a :=
  Proofs.admitted_reachable ha hl hi hs

theorem admitted_finishes_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c : Config (Fin k)} (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ d = done t r ∧ res = r.toCore :=
  Proofs.admitted_finishes_iff ha hl hi d res

theorem result_store_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {c : Config (Fin k)} (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (t : Store (Fin k)) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ d.store = t) ↔
      ∃ r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ res = r.toCore :=
  Proofs.result_store_iff ha hl hi t res

end
section
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat}


theorem segment_length {S : Type} {R : Replies k S}
    (hq : ∀ i s q t, R i s (.values q) t → q.length = 1)
    {a remaining : List (Fin k)} {p q : Values} {s t : S} (h : Segment R a p s remaining q t) :
    q.length + remaining.length = p.length + a.length :=
  Proofs.segment_length hq h

theorem word_history_length {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (h : History (updatingReplies wordReply) hk schedule remaining p s) : p.length + remaining.length = schedule.length :=
  Proofs.word_history_length h

theorem word_outcome_values {hk : Bound k} {schedule : List (Fin k)} {t : Store (Fin k)} {r : NativeResult}
    (h : Outcome (updatingReplies wordReply) schedule (store hk schedule) t r) :
    ∃ p, r = .values p ∧ p.length = schedule.length :=
  Proofs.word_outcome_values h

theorem word_no_finish (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ [])
    {c : Config (Fin k)} (hi : Instantiate .spec (updatingHost wordReply) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) c d res :=
  Proofs.word_no_finish hk schedule hne hi d res

theorem empty_segment_exact {S : Type} {R : Replies k S} (B : Fin k → S → S)
    (hr : ∀ i s q t, R i s (.values q) t → q = [] ∧ t = B i s)
    {a remaining : List (Fin k)} {p q : Values} {s t : S} (h : Segment R a p s remaining q t) :
    ∃ part, a = part ++ remaining ∧ q = p ∧ t = part.foldl (fun s i => B i s) s :=
  Proofs.empty_segment_exact B hr h

theorem empty_outcome_iff (hk : Bound k) (schedule : List (Fin k)) (t : Store (Fin k)) (r : NativeResult) :
    Outcome (updatingReplies emptyReply) schedule (store hk schedule) t r ↔
      t = schedule.foldl (fun s i => bump i s) (store hk schedule) ∧ r = .values [] :=
  Proofs.empty_outcome_iff hk schedule t r

theorem empty_finishes_iff (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (updatingHost emptyReply) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec (updatingHost emptyReply) c d res ↔
      d = done (schedule.foldl (fun s i => bump i s) (store hk schedule)) (.values []) ∧ res = .values [] :=
  Proofs.empty_finishes_iff hk schedule hi d res

theorem absent_adequate (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (absentHost k) (absentReplies k) hk schedule :=
  Proofs.absent_adequate hk schedule

theorem absent_lookup (hk : Bound k) (schedule : List (Fin k)) : Lookup (absentReplies k) hk schedule :=
  Proofs.absent_lookup hk schedule

theorem absent_outcome_iff (hk : Bound k) (schedule : List (Fin k)) (t : Store (Fin k)) (r : NativeResult) :
    Outcome (absentReplies k) schedule (store hk schedule) t r ↔ schedule = [] ∧ t = store hk schedule ∧ r = .values [] :=
  Proofs.absent_outcome_iff hk schedule t r

theorem absent_finishes_iff (hk : Bound k) (schedule : List (Fin k)) {c : Config (Fin k)}
    (hi : Instantiate .spec (absentHost k) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) (d : Config (Fin k)) (res : Result) :
    Entry.Finishes .spec (absentHost k) c d res ↔
      schedule = [] ∧ d = done (store hk schedule) (.values []) ∧ res = .values [] :=
  Proofs.absent_finishes_iff hk schedule hi d res

theorem absent_singleton_pending (hk : Bound k) (i : Fin k) :
    Steps .spec (absentHost k) (entry hk [i]) (parked hk i [] [] (store hk [i])) :=
  Proofs.absent_singleton_pending hk i

theorem absent_parked_terminal (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) (remaining : List (Fin k))
    (p : Values) (s : Store (Fin k)) (hp : History (absentReplies k) hk schedule (i :: remaining) p s) :
    ∀ d, ¬ Step .spec (absentHost k) (parked hk i remaining p s) d :=
  Proofs.absent_parked_terminal hk schedule i remaining p s hp

end
section
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat} {host : HostSemantics (Fin k)}


theorem partial_prefix_cleanup (x y : Val) (tail : List Admin) (s : Store (Fin k)) :
    Step .spec host (trapped [x,y] tail s) (trapped [x] tail s) :=
  Proofs.partial_prefix_cleanup x y tail s

theorem partial_tail_cleanup (w : List Val) (a : Admin) (tail : List Admin) (s : Store (Fin k)) :
    Step .spec host (trapped w (a :: tail) s) (trapped w tail s) :=
  Proofs.partial_tail_cleanup w a tail s

theorem nonvoid_frame_terminal (s : Store (Fin k)) (p : Values) (hne : p ≠ []) :
    ∀ d, ¬ Step .spec host (resultFrame s (.values p)) d :=
  Proofs.nonvoid_frame_terminal s p hne

theorem mixed_word_no_finish {c : Config (Fin 3)}
    (hi : Instantiate .spec (updatingHost wordReply) ((input 3).mapCode V1.Func.toLime).toCore
      (source threeBound mixed) (coreSupplied 3) c) (d : Config (Fin 3)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) c d res :=
  Proofs.mixed_word_no_finish hi d res

theorem mixed_trap_prefix : Steps .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (trapped [.i32 0, .i32 201] (calls threeBound [⟨0, by decide⟩])
      (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))))) :=
  Proofs.mixed_trap_prefix

theorem mixed_partial_trap_finish : Entry.Finishes .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap :=
  Proofs.mixed_partial_trap_finish

end
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite
