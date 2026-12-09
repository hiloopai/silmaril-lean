module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeSchedule
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleModel
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleBridge
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleInstances
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleTransport
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleWitness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.Lime1.Execution.ToCore
variable {host : NativeHost} {src : NativeHost} {R : CallSchedule.Replies} {schedule : List Bool}

theorem module_lookup (b : Bool) : frame.module.funcs[(CallSchedule.index b).toNat]? = some (address b) :=
  Proofs.module_lookup b

theorem call_step (b : Bool) (s : NativeStore) (p : Values) (tail : List Admin) :
    Step host (wrap s (values p ++ .source (.call (CallSchedule.index b)) :: tail))
      (wrap s (values p ++ .invoke (address b) :: tail)) :=
  Proofs.call_step b s p tail

theorem host_return (b : Bool) (s t : NativeStore) (p : Values) (tail : List Admin) (r : NativeResult)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hh : host b s [] (.returned t r)) :
    Step host (wrap s (values p ++ .invoke (address b) :: tail)) (wrap t (values p ++ result r ++ tail)) :=
  Proofs.host_return b s t p tail r hf hh

theorem continuation_values (b : Bool) (s t : NativeStore) (p q : Values) (tail : List Admin)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hh : host b s [] (.returned t (.values q))) :
    Steps host (wrap s (values p ++ .source (.call (CallSchedule.index b)) :: tail)) (wrap t (values (p++q) ++ tail)) :=
  Proofs.continuation_values b s t p q tail hf hh

theorem clear_trap (t : NativeStore) (p : Values) (tail : List Admin) :
    Steps host (wrap t (values p ++ .trap :: tail)) (wrap t [.trap]) :=
  Proofs.clear_trap t p tail

theorem continuation_trap (b : Bool) (s t : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hh : host b s [] (.returned t .trap)) :
    Steps host (wrap s (values p ++ .source (.call (CallSchedule.index b)) :: tail)) (wrap t [.trap]) :=
  Proofs.continuation_trap b s t p tail hf hh

theorem segment_trans {a b c : List Bool} {p q r : Values} {s t u : NativeStore}
    (h₁ : Segment host a p s b q t) (h₂ : Segment host b q t c r u) : Segment host a p s c r u :=
  Proofs.segment_trans h₁ h₂

theorem segment_suffix {a b : List Bool} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t) : b.IsSuffix a :=
  Proofs.segment_suffix h

theorem lookup_of_after (h : LookupAfter host schedule) : Lookup host schedule :=
  Proofs.lookup_of_after h

theorem segment_continuation {a b : List Bool} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t)
    (hl : ∀ head remaining v u, Segment host a p s (head :: remaining) v u →
      u.funcs[(address head).value]? = some (.host ⟨[], []⟩ head)) :
    Steps host (body a p s) (body b q t) :=
  Proofs.segment_continuation h hl

theorem initial_body (schedule : List Bool) (host : NativeHost) :
    Step host (NoStart.initial (CallSchedule.prepared schedule)) (body schedule [] (CallSchedule.prepared schedule).store) :=
  Proofs.initial_body schedule host

theorem history_reached (hl : Lookup host schedule) {remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History host schedule remaining p s) : Steps host (NoStart.initial (CallSchedule.prepared schedule)) (body remaining p s) :=
  Proofs.history_reached hl hp

theorem outcome_frame (hl : Lookup host schedule) {t : NativeStore} {r : NativeResult} (hr : Outcome host schedule t r) :
    Steps host (NoStart.initial (CallSchedule.prepared schedule)) (resultFrame t r) :=
  Proofs.outcome_frame hl hr

theorem instantiate_of_outcome (hl : Lookup host schedule) {t : NativeStore} {r : NativeResult}
    (hr : Outcome host schedule t r) (hv : CallerStart.VoidResult r) :
    Instantiation host CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      t (CallSchedule.prepared schedule).module r :=
  Proofs.instantiate_of_outcome hl hr hv

theorem runtime_history_funcs (reply : Bool → Nat → NativeResult)
    {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (h : History (runtimeHost reply) schedule remaining p s) : s.funcs = (CallSchedule.prepared schedule).store.funcs :=
  Proofs.runtime_history_funcs reply h

theorem runtime_lookup (reply : Bool → Nat → NativeResult) (schedule : List Bool) : Lookup (runtimeHost reply) schedule :=
  Proofs.runtime_lookup reply schedule

theorem lookup_zero (host : NativeHost) : Lookup host [] :=
  Proofs.lookup_zero host

theorem zero_instantiation (host : NativeHost) :
    Instantiation host CallSchedule.input (CallSchedule.sourceModule []) [.func ⟨0⟩, .func ⟨1⟩]
      (CallSchedule.prepared []).store (CallSchedule.prepared []).module (.values []) :=
  Proofs.zero_instantiation host

theorem count_segment (part remaining : List Bool) (p : Values) (s : NativeStore) :
    Segment (runtimeHost emptyReply) (part ++ remaining) p s remaining p
      (part.foldl (fun s b => bump b s) s) :=
  Proofs.count_segment part remaining p s

theorem count_history (schedule : List Bool) : History (runtimeHost emptyReply) schedule [] []
    (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store) :=
  Proofs.count_history schedule

theorem count_instantiation (schedule : List Bool) :
    Instantiation (runtimeHost emptyReply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store) (CallSchedule.prepared schedule).module (.values []) :=
  Proofs.count_instantiation schedule

theorem count_globals (schedule : List Bool) :
    (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store).globals = schedule.map global :=
  Proofs.count_globals schedule

theorem mixed_word_history : History (runtimeHost wordReply) CallSchedule.mixed []
    [.int .i32 7, .int .i32 101, .int .i32 9]
    (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store))) :=
  Proofs.mixed_word_history

theorem mixed_second_seen : Steps (runtimeHost wordReply) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (wrap (bump false (CallSchedule.prepared CallSchedule.mixed).store)
      (values [.int .i32 7] ++ .invoke (address true) :: calls [false])) :=
  Proofs.mixed_second_seen

theorem mixed_second_reply :
    (bump false (CallSchedule.prepared CallSchedule.mixed).store).globals = [global false] ∧
    runtimeHost wordReply true (bump false (CallSchedule.prepared CallSchedule.mixed).store) []
      (.returned (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (.values [.int .i32 101])) :=
  Proofs.mixed_second_reply

theorem mixed_word_frame : Steps (runtimeHost wordReply) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) :=
  Proofs.mixed_word_frame

theorem mixed_trap_instantiation : Instantiation (runtimeHost rightTrapReply) CallSchedule.input
    (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (CallSchedule.prepared CallSchedule.mixed).module .trap :=
  Proofs.mixed_trap_instantiation

theorem initial_related (schedule : List Bool) : StoreRel (CallSchedule.prepared schedule).store (CallSchedule.store schedule) :=
  Proofs.initial_related schedule

theorem history_lift (hs : ReplyLift src R schedule) {remaining : List Bool} {p : Values}
    {cs : Silmaril.Wasm.Execution.Core.Store Bool} (h : CallSchedule.History R schedule remaining p cs) :
    ∃ ns, History src schedule remaining p ns ∧ StoreRel ns cs :=
  Proofs.history_lift hs h

theorem outcome_lift (hs : ReplyLift src R schedule) {ct : Silmaril.Wasm.Execution.Core.Store Bool} {r : NativeResult}
    (hr : CallSchedule.Outcome R schedule ct r) : ∃ nt, Outcome src schedule nt r ∧ StoreRel nt ct :=
  Proofs.outcome_lift hs hr

theorem native_of_core_outcome (hs : ReplyLift src R schedule) (hl : Lookup src schedule)
    {ct : Silmaril.Wasm.Execution.Core.Store Bool} {r : NativeResult}
    (hr : CallSchedule.Outcome R schedule ct r) (hv : CallerStart.VoidResult r) :
    ∃ nt, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ StoreRel nt ct :=
  Proofs.native_of_core_outcome hs hl hr hv

theorem transported_finish {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    {nt : NativeStore} {r : NativeResult}
    (hn : V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r) :
    ∃ d, Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (CallSchedule.entry schedule) d r.toCore ∧ StoreRel nt d.store :=
  Proofs.transported_finish hl hc hn

theorem projected_instantiation_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hs : ReplyLift src R schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store Bool → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSchedule.Outcome R schedule ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) :=
  Proofs.projected_instantiation_iff ha hlc hs hln hl hc P r

theorem module_exact {nt : NativeStore} {r : NativeResult} {m : ModuleInst}
    (h : V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] nt m r) :
    m = (CallSchedule.prepared schedule).module :=
  Proofs.module_exact h

theorem finite_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hs : ReplyLift src R schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r) ↔ ∃ nt, Outcome src schedule nt r ∧ CallerStart.VoidResult r :=
  Proofs.finite_iff ha hlc hs hln hl hc r

theorem projected_finish {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hs : ReplyLift src R schedule) (hln : Lookup src schedule)
    {c d : Silmaril.Wasm.Execution.Core.Config Bool} {res : Silmaril.Wasm.Execution.Core.Result}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] c)
    (hf : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host c d res) :
    ∃ nt r, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ StoreRel nt d.store ∧ d.frame = CallSchedule.frame ∧ res = r.toCore :=
  Proofs.projected_finish ha hlc hs hln hi hf

theorem bump_wf (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (bump b s) :=
  Proofs.bump_wf b s h

theorem bump_frontier (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (bump b s) :=
  Proofs.bump_frontier b s

theorem erase_bump (b : Bool) (s : Silmaril.Wasm.Execution.Core.Store Bool) :
    Store.erase (CallSchedule.bump b s) = CallSchedule.bump b (Store.erase s) :=
  Proofs.erase_bump b s

theorem bump_square (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) :
    (bump b s).toCore = CallSchedule.bump b s.toCore :=
  Proofs.bump_square b s

theorem related_length {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Bool}
    (h : StoreRel ns cs) : cs.globals.length = ns.globals.length :=
  Proofs.related_length h

theorem related_bump (b : Bool) {ns : NativeStore} {cs : Silmaril.Wasm.Execution.Core.Store Bool}
    (h : StoreRel ns cs) : StoreRel (bump b ns) (CallSchedule.bump b cs) :=
  Proofs.related_bump b h

theorem runtime_compatible (reply : Bool → Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) :=
  Proofs.runtime_compatible reply

theorem core_compatible (reply : Bool → Nat → NativeResult) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (coreHost reply) :=
  Proofs.core_compatible reply

theorem runtime_reply_lift (reply : Bool → Nat → NativeResult) (schedule : List Bool) :
    ReplyLift (runtimeHost reply) (coreReplies reply) schedule :=
  Proofs.runtime_reply_lift reply schedule

theorem runtime_projected_iff (reply : Bool → Nat → NativeResult) (schedule : List Bool)
    (P : Silmaril.Wasm.Execution.Core.Store Bool → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation (runtimeHost reply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSchedule.Outcome (coreReplies reply) schedule ct r ∧ CallerStart.VoidResult r ∧
      P (Store.erase ct) :=
  Proofs.runtime_projected_iff reply schedule P r

theorem allocated_wf (schedule : List Bool) :
    Silmaril.Wasm.Lime1.Execution.StoreWF ((CallSchedule.prepared schedule).store.mapCode V1.Func.toLime) :=
  Proofs.allocated_wf schedule

theorem initial_core_related (schedule : List Bool) :
    Transport.CoreRelated (NoStart.initial (CallSchedule.prepared schedule)) (CallSchedule.invocation schedule) :=
  Proofs.initial_core_related schedule

theorem transported_steps {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool} {schedule : List Bool} {c : V1.Execution.Config Bool}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hs : V1.Execution.Steps src (NoStart.initial (CallSchedule.prepared schedule)) c) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] (CallSchedule.entry schedule) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSchedule.entry schedule) d ∧ Transport.CoreRelated c d :=
  Proofs.transported_steps hl hc hs

theorem transported_history {src : NativeHost} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool} {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hlookup : Lookup src schedule) (hh : History src schedule remaining p s) :
    ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] (CallSchedule.entry schedule) ∧
      Silmaril.Wasm.Execution.Core.Steps .spec host (CallSchedule.entry schedule) d ∧ Transport.CoreRelated (body remaining p s) d :=
  Proofs.transported_history hl hc hlookup hh

theorem word_no_instantiation (schedule : List Bool) (hne : schedule ≠ []) (t : NativeStore) (m : ModuleInst) (r : NativeResult) :
    ¬ Instantiation (runtimeHost wordReply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] t m r :=
  Proofs.word_no_instantiation schedule hne t m r

theorem transported_mixed_word : ∃ d,
    Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost wordReply) (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source CallSchedule.mixed) [.func 0, .func 1] (CallSchedule.entry CallSchedule.mixed) ∧
    Silmaril.Wasm.Execution.Core.Steps .spec (coreHost wordReply) (CallSchedule.entry CallSchedule.mixed) d ∧
    Transport.CoreRelated (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) d :=
  Proofs.transported_mixed_word

theorem transported_mixed_trap : ∃ d,
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (coreHost rightTrapReply) (CallSchedule.entry CallSchedule.mixed) d .trap ∧
    StoreRel (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) d.store :=
  Proofs.transported_mixed_trap

theorem mixed_chosen_lifts (ns : NativeStore)
    (hn : History (runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7] ns)
    (hrel : StoreRel ns (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) :
    ∃ nt nu, runtimeHost wordReply true ns [] (.returned nt (.values [.int .i32 101])) ∧
      History (runtimeHost wordReply) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt ∧
      StoreRel nt (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) ∧
      runtimeHost wordReply false nt [] (.returned nu (.values [.int .i32 9])) ∧
      History (runtimeHost wordReply) CallSchedule.mixed [] [.int .i32 7, .int .i32 101, .int .i32 9] nu ∧
      StoreRel nu (CallSchedule.bump false (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed)))) :=
  Proofs.mixed_chosen_lifts ns hn hrel

theorem forward_not_reply_lift :
    HostSemantics.Compatible (H := Bool) V1.Func.toLime (fun _ _ _ _ => False) (fun _ _ _ _ => False) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (fun _ _ _ _ => False) (coreHost emptyReply) ∧
    Lookup (fun _ _ _ _ => False) [false] ∧
    CallSchedule.Lookup (coreReplies emptyReply) [false] ∧
    ¬ ReplyLift (fun _ _ _ _ => False) (coreReplies emptyReply) [false] :=
  Proofs.forward_not_reply_lift

end Silmaril.Wasm.V1.SOS.NativeSchedule
