module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Lift
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Bridge
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Witness
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Independence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport
section
open ImportFamily
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}


theorem initial_related (hk : Bound k) (schedule : List (Fin k)) : StoreRel (prepared hk schedule).store (store hk schedule) :=
  Proofs.initial_related hk schedule

theorem segment_lift_from (hs : ReplyLift src R hk schedule)
    {a b : List (Fin k)} {p q : Values} {cs ct : Silmaril.Wasm.Execution.Core.Store (Fin k)} {ns : NativeStore k}
    (hc : History R hk schedule a p cs) (hn : NativeHistory src hk schedule a p ns) (hrel : StoreRel ns cs)
    (hseg : Segment R a p cs b q ct) :
    ∃ nt, Segment (nativeReplies src) a p ns b q nt ∧ StoreRel nt ct :=
  Proofs.segment_lift_from hs hc hn hrel hseg

theorem history_lift (hs : ReplyLift src R hk schedule) {remaining : List (Fin k)} {p : Values}
    {cs : Silmaril.Wasm.Execution.Core.Store (Fin k)} (h : History R hk schedule remaining p cs) :
    ∃ ns, NativeHistory src hk schedule remaining p ns ∧ StoreRel ns cs :=
  Proofs.history_lift hs h

theorem outcome_lift (hs : ReplyLift src R hk schedule) {ct : Silmaril.Wasm.Execution.Core.Store (Fin k)} {r : NativeResult}
    (hr : Outcome R schedule (store hk schedule) ct r) : ∃ nt, NativeOutcome src hk schedule nt r ∧ StoreRel nt ct :=
  Proofs.outcome_lift hs hr

theorem native_of_core_outcome (hs : ReplyLift src R hk schedule) (hl : NativeLookup src hk schedule)
    {ct : Silmaril.Wasm.Execution.Core.Store (Fin k)} {r : NativeResult}
    (hr : Outcome R schedule (store hk schedule) ct r) (hv : CallerStart.VoidResult r) :
    ∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧ StoreRel nt ct :=
  Proofs.native_of_core_outcome hs hl hr hv

end
section
open Silmaril.Wasm.Execution.Runtime
open ImportFamily ImportFamilyFinite
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}


theorem transported_finish {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) {nt : NativeStore k} {r : NativeResult}
    (hn : V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r) :
    ∃ d, Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (entry hk schedule) d r.toCore ∧ StoreRel nt d.store :=
  Proofs.transported_finish hl hc hn

theorem projected_instantiation_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome R schedule (store hk schedule) ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) :=
  Proofs.projected_instantiation_iff ha hlc hs hln hl hc P r

theorem projected_instantiation_iff_of_after {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : LookupAfter R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookupAfter src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome R schedule (store hk schedule) ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) :=
  Proofs.projected_instantiation_iff_of_after ha hlc hs hln hl hc P r

theorem finite_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r) ↔
      ∃ nt, NativeOutcome src hk schedule nt r ∧ CallerStart.VoidResult r :=
  Proofs.finite_iff ha hlc hs hln hl hc r

theorem projected_finish {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookup src hk schedule)
    {c d : Silmaril.Wasm.Execution.Core.Config (Fin k)} {res : Silmaril.Wasm.Execution.Core.Result}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c)
    (hf : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host c d res) :
    ∃ nt r, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      StoreRel nt d.store ∧ d.frame = frame k ∧ res = r.toCore :=
  Proofs.projected_finish ha hlc hs hln hi hf

theorem module_exact {nt : NativeStore k} {r : NativeResult} {m : ModuleInst}
    (h : V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt m r) : m = moduleInstance k :=
  Proofs.module_exact h

end
section
open Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.Lime1.Execution.ToCore
open ImportFamily ImportFamilyFinite
variable {k : Nat}


theorem bump_wf (i : Fin k) (s : Silmaril.Wasm.Lime1.Execution.Store (Fin k)) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (nativeBump i s) :=
  Proofs.bump_wf i s h

theorem bump_frontier (i : Fin k) (s : Silmaril.Wasm.Lime1.Execution.Store (Fin k)) :
    Silmaril.Wasm.Lime1.Execution.StoreExt s (nativeBump i s) :=
  Proofs.bump_frontier i s

theorem erase_bump (i : Fin k) (s : Silmaril.Wasm.Execution.Core.Store (Fin k)) :
    Store.erase (bump i s) = bump i (Store.erase s) :=
  Proofs.erase_bump i s

theorem bump_square (i : Fin k) (s : Silmaril.Wasm.Lime1.Execution.Store (Fin k)) :
    (nativeBump i s).toCore = bump i s.toCore :=
  Proofs.bump_square i s

theorem related_length {ns : NativeStore k} {cs : Silmaril.Wasm.Execution.Core.Store (Fin k)}
    (h : StoreRel ns cs) : cs.globals.length = ns.globals.length :=
  Proofs.related_length h

theorem related_bump (i : Fin k) {ns : NativeStore k} {cs : Silmaril.Wasm.Execution.Core.Store (Fin k)}
    (h : StoreRel ns cs) : StoreRel (nativeBump i ns) (bump i cs) :=
  Proofs.related_bump i h

theorem runtime_compatible (reply : Fin k → Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) :=
  Proofs.runtime_compatible reply

theorem core_compatible (reply : Fin k → Nat → NativeResult) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (updatingHost reply) :=
  Proofs.core_compatible reply

theorem runtime_reply_lift (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ReplyLift (runtimeHost reply) (updatingReplies reply) hk schedule :=
  Proofs.runtime_reply_lift reply hk schedule

theorem runtime_projected_iff (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k))
    (P : Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation (runtimeHost reply) (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome (updatingReplies reply) schedule (store hk schedule) ct r ∧ CallerStart.VoidResult r ∧ P (Store.erase ct) :=
  Proofs.runtime_projected_iff reply hk schedule P r

end
section
open ImportFamily


theorem mixed_first_history (reply : Fin 3 → Nat → NativeResult) (hr : reply ⟨0, by decide⟩ 0 = .values [.int .i32 0]) :
    History (updatingReplies reply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] mixedFirst :=
  Proofs.mixed_first_history reply hr

theorem mixed_second_history (reply : Fin 3 → Nat → NativeResult) (h₀ : reply ⟨0, by decide⟩ 0 = .values [.int .i32 0])
    (h₂ : reply ⟨2, by decide⟩ 1 = .values [.int .i32 201]) :
    History (updatingReplies reply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] mixedSecond :=
  Proofs.mixed_second_history reply h₀ h₂

theorem mixed_return_lift_from {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hrel : StoreRel ns mixedFirst) :
    ∃ nt, runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond ∧ nt.funcs[1]? = some (.host ⟨[], []⟩ (⟨1, by decide⟩ : Fin 3)) ∧
      V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
        (nativeBody threeBound [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt) :=
  Proofs.mixed_return_lift_from hn hrel

theorem mixed_suffix_lift_from {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hrel : StoreRel ns mixedFirst) :
    ∃ nt, Segment (nativeReplies (runtimeHost wordReply)) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns
      [⟨0, by decide⟩] [.int .i32 0, .int .i32 201, .int .i32 102] nt ∧ StoreRel nt mixedTrap :=
  Proofs.mixed_suffix_lift_from hn hrel

theorem mixed_threaded_return :
    ∃ ns nt, NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns ∧
      StoreRel ns mixedFirst ∧ runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond :=
  Proofs.mixed_threaded_return

theorem mixed_trap_lift_from {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] ns)
    (hrel : StoreRel ns mixedSecond) :
    ∃ nt, runtimeHost thirdTrapReply (⟨1, by decide⟩ : Fin 3) ns [] (.returned nt .trap) ∧ StoreRel nt mixedTrap ∧
      V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) .trap :=
  Proofs.mixed_trap_lift_from hn hrel

theorem mixed_trap_reflection :
    ∃ nt, V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) .trap ∧
      StoreRel nt mixedTrap :=
  Proofs.mixed_trap_reflection

theorem mixed_empty_reflection :
    ∃ nt, V1.Execution.Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) (.values []) ∧
      StoreRel nt (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) :=
  Proofs.mixed_empty_reflection

theorem mixed_stores : mixedFirst.globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore] ∧
    mixedSecond.globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore, (global (⟨2, by decide⟩ : Fin 3)).toCore] ∧
    mixedTrap.globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore, (global (⟨2, by decide⟩ : Fin 3)).toCore, (global (⟨1, by decide⟩ : Fin 3)).toCore] :=
  Proofs.mixed_stores

end
section
open ImportFamily
variable {k : Nat}


theorem extra_compatible :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost (wordReply : Fin k → Nat → NativeResult)) extraHost :=
  Proofs.extra_compatible

theorem extra_history_funcs {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values}
    {s : Silmaril.Wasm.Execution.Core.Store (Fin k)} (hh : History (extraReplies k) hk schedule remaining p s) :
    s.funcs = (store hk schedule).funcs :=
  Proofs.extra_history_funcs hh

theorem extra_lookup (hk : Bound k) (schedule : List (Fin k)) : Lookup (extraReplies k) hk schedule :=
  Proofs.extra_lookup hk schedule

theorem no_extra_reply_lift : ¬ ReplyLift (runtimeHost wordReply) (extraReplies 3) threeBound mixed :=
  Proofs.no_extra_reply_lift

theorem forward_lookup_not_lift :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) (runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) extraHost ∧
    NativeLookup (runtimeHost wordReply) threeBound mixed ∧ Lookup (extraReplies 3) threeBound mixed ∧
    ¬ ReplyLift (runtimeHost wordReply) (extraReplies 3) threeBound mixed :=
  Proofs.forward_lookup_not_lift

end
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport
