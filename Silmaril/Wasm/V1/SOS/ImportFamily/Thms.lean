module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyCoreAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyHistory
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNative
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyModels
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyWitness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily
section
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution Silmaril.Wasm.V1.Validation
variable {k : Nat}


theorem index_roundtrip (hk : Bound k) (i : Fin k) : (index hk i).toNat = i.val :=
  Proofs.index_roundtrip hk i

theorem start_roundtrip (hk : Bound k) : (startIndex hk).toNat = k :=
  Proofs.start_roundtrip hk

theorem index_injective (hk : Bound k) : Function.Injective (index hk) :=
  Proofs.index_injective hk

theorem address_injective : Function.Injective (@address k) :=
  Proofs.address_injective

theorem input_length : (input k).funcs.length = k :=
  Proofs.input_length

theorem supplied_length : (supplied k).length = k :=
  Proofs.supplied_length

theorem declarations_length : (declarations k).length = k :=
  Proofs.declarations_length

theorem supplied_lookup (i : Fin k) : (supplied k)[i.val]? = some (.func (address i)) :=
  Proofs.supplied_lookup i

theorem allocated_length (hk : Bound k) (schedule : List (Fin k)) : (prepared hk schedule).store.funcs.length = k+1 :=
  Proofs.allocated_length hk schedule

theorem allocated_count_bound (hk : Bound k) : k+1 ≤ 2^32 :=
  Proofs.allocated_count_bound hk

theorem host_injective : Function.Injective (fun i : Fin k => (.host ⟨[], []⟩ i : Silmaril.Wasm.Execution.Runtime.FuncInst V1.Func (Fin k))) :=
  Proofs.host_injective

theorem input_lookup (i : Fin k) : (input k).funcs[i.val]? = some (.host ⟨[], []⟩ i) :=
  Proofs.input_lookup i

theorem module_lookup (hk : Bound k) (i : Fin k) :
    (moduleInstance k).funcs[(index hk i).toNat]? = some (address i) :=
  Proofs.module_lookup hk i

theorem module_start_lookup : (moduleInstance k).funcs[k]? = some ⟨k⟩ :=
  Proofs.module_start_lookup

theorem context_funcs (hk : Bound k) (schedule : List (Fin k)) :
    (moduleContext (sourceModule hk schedule)).funcs = List.replicate (k+1) ⟨[], []⟩ :=
  Proofs.context_funcs hk schedule

theorem calls_typed (hk : Bound k) (schedule : List (Fin k)) (C : Context)
    (hf : ∀ i, C.funcs[(index hk i).toNat]? = some ⟨[], []⟩) :
    ExprType C (schedule.map (fun i => .call (index hk i))) [] [] :=
  Proofs.calls_typed hk schedule C hf

theorem valid (hk : Bound k) (schedule : List (Fin k)) : ModuleValid (sourceModule hk schedule) :=
  Proofs.valid hk schedule

theorem imports (hk : Bound k) (schedule : List (Fin k)) : ImportsMatch (input k) (sourceModule hk schedule) (supplied k) :=
  Proofs.imports hk schedule

theorem importedInstance_eq : importedInstance (supplied k) = {funcs := List.ofFn (fun i : Fin k => address i)} :=
  Proofs.importedInstance_eq

theorem allocate_exact (hk : Bound k) (schedule : List (Fin k)) :
    allocate? (input k) (sourceModule hk schedule) (supplied k) = some ((prepared hk schedule).store, moduleInstance k) :=
  Proofs.allocate_exact hk schedule

theorem prepare_exact (hk : Bound k) (schedule : List (Fin k)) :
    prepare? (input k) (sourceModule hk schedule) (supplied k) = some (prepared hk schedule) :=
  Proofs.prepare_exact hk schedule

end
section
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
variable {k : Nat}


theorem input_wf : Silmaril.Wasm.Lime1.Execution.StoreWF ((input k).mapCode V1.Func.toLime) :=
  Proofs.input_wf

theorem bounds (hk : Bound k) (schedule : List (Fin k)) :
    Silmaril.Wasm.Lime1.Execution.InstantiationBounds ((input k).mapCode V1.Func.toLime) (sourceModule hk schedule).toLime :=
  Proofs.bounds hk schedule

theorem core_supplied_parts :
    Core.ExternAddr.funcs (coreSupplied k) = List.ofFn (fun i : Fin k => i.val) ∧
    Core.ExternAddr.tags (coreSupplied k) = [] ∧ Core.ExternAddr.globals (coreSupplied k) = [] ∧
    Core.ExternAddr.mems (coreSupplied k) = [] ∧ Core.ExternAddr.tables (coreSupplied k) = [] :=
  Proofs.core_supplied_parts

theorem allocation (hk : Bound k) (schedule : List (Fin k)) :
    Core.allocModule? ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) [] [] [] =
      some (store hk schedule, (moduleInstance k).toCore) :=
  Proofs.allocation hk schedule

theorem supplied_toCore : (supplied k).map Silmaril.Wasm.Execution.Runtime.ExternVal.toCore = coreSupplied k :=
  Proofs.supplied_toCore

theorem instantiate_inv (hk : Bound k) (schedule : List (Fin k)) {host : Core.HostSemantics (Fin k)} {c : Core.Config (Fin k)}
    (h : Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) : c = entry hk schedule :=
  Proofs.instantiate_inv hk schedule h

theorem exists_entry (hk : Bound k) (schedule : List (Fin k)) (host : Core.HostSemantics (Fin k)) :
    Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) (entry hk schedule) :=
  Proofs.exists_entry hk schedule host

end
section
variable {k : Nat} {S : Type} {R : Replies k S}


theorem segment_trans {a b c : List (Fin k)} {p q r : Values} {s t u : S}
    (h₁ : Segment R a p s b q t) (h₂ : Segment R b q t c r u) : Segment R a p s c r u :=
  Proofs.segment_trans h₁ h₂

theorem segment_suffix {a b : List (Fin k)} {p q : Values} {s t : S}
    (h : Segment R a p s b q t) : b.IsSuffix a :=
  Proofs.segment_suffix h

theorem segment_remaining_le {a b : List (Fin k)} {p q : Values} {s t : S}
    (h : Segment R a p s b q t) : b.length ≤ a.length :=
  Proofs.segment_remaining_le h

theorem empty_segment (B : Fin k → S → S) (hr : ∀ i s, R i s (.values []) (B i s))
    (part remaining : List (Fin k)) (p : Values) (s : S) :
    Segment R (part ++ remaining) p s remaining p (part.foldl (fun s i => B i s) s) :=
  Proofs.empty_segment B hr part remaining p s

end
section
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {k : Nat} {host : NativeHost k}


theorem prepared_lookup (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) :
    (prepared hk schedule).store.funcs[i.val]? = some (.host ⟨[], []⟩ i) :=
  Proofs.prepared_lookup hk schedule i

theorem native_start_lookup (hk : Bound k) (schedule : List (Fin k)) :
    (prepared hk schedule).store.funcs[k]? = some (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule)) :=
  Proofs.native_start_lookup hk schedule

theorem native_lookup_of_after {hk : Bound k} {schedule : List (Fin k)}
    (h : NativeLookupAfter host hk schedule) : NativeLookup host hk schedule :=
  Proofs.native_lookup_of_after h

theorem native_continuation_values (hk : Bound k) (i : Fin k) (s t : NativeStore k) (p q : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (hh : host i s [] (.returned t (.values q))) :
    Steps host (nativeWrap s (values p ++ .source (.call (index hk i)) :: tail))
      (nativeWrap t (values (p++q) ++ tail)) :=
  Proofs.native_continuation_values hk i s t p q tail hf hh

theorem native_continuation_trap (hk : Bound k) (i : Fin k) (s t : NativeStore k) (p : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (hh : host i s [] (.returned t .trap)) :
    Steps host (nativeWrap s (values p ++ .source (.call (index hk i)) :: tail)) (nativeWrap t [.trap]) :=
  Proofs.native_continuation_trap hk i s t p tail hf hh

theorem native_segment_continuation (hk : Bound k) {a b : List (Fin k)} {p q : Values} {s t : NativeStore k}
    (h : Segment (nativeReplies host) a p s b q t)
    (hl : ∀ i remaining v u, Segment (nativeReplies host) a p s (i :: remaining) v u →
      u.funcs[i.val]? = some (.host ⟨[], []⟩ i)) :
    Steps host (nativeBody hk a p s) (nativeBody hk b q t) :=
  Proofs.native_segment_continuation hk h hl

theorem native_initial_body (hk : Bound k) (schedule : List (Fin k)) (host : NativeHost k) :
    Step host (NoStart.initial (prepared hk schedule)) (nativeBody hk schedule [] (prepared hk schedule).store) :=
  Proofs.native_initial_body hk schedule host

theorem native_history_reached {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hl : NativeLookup host hk schedule) (hp : NativeHistory host hk schedule remaining p s) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeBody hk remaining p s) :=
  Proofs.native_history_reached hl hp

theorem native_outcome_frame {hk : Bound k} {schedule : List (Fin k)} {t : NativeStore k} {r : NativeResult}
    (hl : NativeLookup host hk schedule) (hr : Outcome (nativeReplies host) schedule (prepared hk schedule).store t r) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeResultFrame t r) :=
  Proofs.native_outcome_frame hl hr

theorem native_instantiation_of_outcome {hk : Bound k} {schedule : List (Fin k)} {t : NativeStore k} {r : NativeResult}
    (hl : NativeLookup host hk schedule) (hr : Outcome (nativeReplies host) schedule (prepared hk schedule).store t r)
    (hv : CallerStart.VoidResult r) :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t (moduleInstance k) r :=
  Proofs.native_instantiation_of_outcome hl hr hv

end
section
open Silmaril.Wasm.Execution.Core
variable {k : Nat} {host : HostSemantics (Fin k)}


theorem core_module_lookup (hk : Bound k) (i : Fin k) : (frame k).module.funcs[(index hk i).toNat]? = some i.val :=
  Proofs.core_module_lookup hk i

theorem store_lookup (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) :
    (store hk schedule).funcs[i.val]? = some (hostFunction i) :=
  Proofs.store_lookup hk schedule i

theorem store_start_lookup (hk : Bound k) (schedule : List (Fin k)) :
    (store hk schedule).funcs[k]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule).toLime)) :=
  Proofs.store_start_lookup hk schedule

theorem translated_calls (hk : Bound k) (schedule : List (Fin k)) :
    V1.Expr.toCore (schedule.map (fun i => .call (index hk i))) = schedule.map (fun i => Wasm.Instr.call (index hk i)) :=
  Proofs.translated_calls hk schedule

theorem function_code (hk : Bound k) (schedule : List (Fin k)) :
    (function hk schedule).toCore = ⟨⟨0⟩, [], schedule.map (fun i => .call (index hk i))⟩ :=
  Proofs.function_code hk schedule

theorem start_step (hk : Bound k) (schedule : List (Fin k)) (host : HostSemantics (Fin k)) :
    Step .spec host (entry hk schedule) (invocation hk schedule) :=
  Proofs.start_step hk schedule host

theorem invoke_step (hk : Bound k) (schedule : List (Fin k)) (host : HostSemantics (Fin k)) :
    Step .spec host (invocation hk schedule) (body hk schedule [] (store hk schedule)) :=
  Proofs.invoke_step hk schedule host

theorem entry_prefix (hk : Bound k) (schedule : List (Fin k)) (host : HostSemantics (Fin k)) :
    Steps .spec host (entry hk schedule) (body hk schedule [] (store hk schedule)) :=
  Proofs.entry_prefix hk schedule host

theorem call_continuation_step (hk : Bound k) (i : Fin k) (s : Store (Fin k)) (p : List Val) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (hostFunction i)) :
    Step .spec host (wrap s (vals p ++ .plain (.call (index hk i)) :: tail))
      (wrap s (vals p ++ ([.ref (.func i.val), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))) :=
  Proofs.call_continuation_step hk i s p tail hf

theorem continuation_values (hk : Bound k) (i : Fin k) (s t : Store (Fin k)) (p q : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (hostFunction i))
    (hh : host i s [] (.returned t (.values (CallSchedule.coreValues q)))) :
    Steps .spec host (wrap s (vals (CallSchedule.coreValues p) ++ .plain (.call (index hk i)) :: tail))
      (wrap t (vals (CallSchedule.coreValues (p ++ q)) ++ tail)) :=
  Proofs.continuation_values hk i s t p q tail hf hh

theorem lookup_of_after {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}
    (h : LookupAfter R hk schedule) : Lookup R hk schedule :=
  Proofs.lookup_of_after h

theorem segment_continuation {R : CoreReplies k} {hk : Bound k} {schedule a b : List (Fin k)} {p q : Values} {s t : Store (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (history : History R hk schedule a p s)
    (segment : Segment R a p s b q t) : Steps .spec host (body hk a p s) (body hk b q t) :=
  Proofs.segment_continuation ha hl history segment

theorem history_reached {R : CoreReplies k} {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hp : History R hk schedule remaining p s) :
    Steps .spec host (entry hk schedule) (body hk remaining p s) :=
  Proofs.history_reached ha hl hp

theorem trap_to_frame (w : List Val) (tail : List Admin) (s : Store (Fin k)) :
    Steps .spec host (wrap s (vals w ++ .trap :: tail)) (resultFrame s .trap) :=
  Proofs.trap_to_frame w tail s

theorem outcome_frame {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)} {t : Store (Fin k)} {r : NativeResult}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hr : Outcome R schedule (store hk schedule) t r) :
    Steps .spec host (entry hk schedule) (resultFrame t r) :=
  Proofs.outcome_frame ha hl hr

theorem finishes_of_outcome {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)} {t : Store (Fin k)} {r : NativeResult}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hr : Outcome R schedule (store hk schedule) t r)
    (hv : CallerStart.VoidResult r) : Entry.Finishes .spec host (entry hk schedule) (done t r) r.toCore :=
  Proofs.finishes_of_outcome ha hl hr hv

end
section
open Silmaril.Wasm.Execution.Runtime
variable {k : Nat}


theorem runtime_history_funcs (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (h : NativeHistory (runtimeHost reply) hk schedule remaining p s) : s.funcs = (prepared hk schedule).store.funcs :=
  Proofs.runtime_history_funcs reply h

theorem runtime_lookup (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    NativeLookup (runtimeHost reply) hk schedule :=
  Proofs.runtime_lookup reply hk schedule

theorem updating_adequate (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (updatingHost reply) (updatingReplies reply) hk schedule :=
  Proofs.updating_adequate reply hk schedule

theorem updating_history_funcs (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)}
    {p : Values} {s : Silmaril.Wasm.Execution.Core.Store (Fin k)} (h : History (updatingReplies reply) hk schedule remaining p s) :
    s.funcs = (store hk schedule).funcs :=
  Proofs.updating_history_funcs reply h

theorem updating_lookup (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    Lookup (updatingReplies reply) hk schedule :=
  Proofs.updating_lookup reply hk schedule

theorem native_count_history (hk : Bound k) (schedule : List (Fin k)) :
    NativeHistory (runtimeHost emptyReply) hk schedule [] []
      (schedule.foldl (fun s i => nativeBump i s) (prepared hk schedule).store) :=
  Proofs.native_count_history hk schedule

theorem native_count_instantiation (hk : Bound k) (schedule : List (Fin k)) :
    V1.Execution.Instantiation (runtimeHost emptyReply) (input k) (sourceModule hk schedule) (supplied k)
      (schedule.foldl (fun s i => nativeBump i s) (prepared hk schedule).store) (moduleInstance k) (.values []) :=
  Proofs.native_count_instantiation hk schedule

theorem count_history (hk : Bound k) (schedule : List (Fin k)) :
    History (updatingReplies emptyReply) hk schedule [] []
      (schedule.foldl (fun s i => bump i s) (store hk schedule)) :=
  Proofs.count_history hk schedule

theorem count_finish (hk : Bound k) (schedule : List (Fin k)) :
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost emptyReply) (entry hk schedule)
      (done (schedule.foldl (fun s i => bump i s) (store hk schedule)) (.values [])) (.values []) :=
  Proofs.count_finish hk schedule

theorem every_entry_count_finish (hk : Bound k) (schedule : List (Fin k)) {c : Silmaril.Wasm.Execution.Core.Config (Fin k)}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec (updatingHost emptyReply) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) :
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost emptyReply) c
      (done (schedule.foldl (fun s i => bump i s) (store hk schedule)) (.values [])) (.values []) :=
  Proofs.every_entry_count_finish hk schedule hi

theorem native_count_globals (hk : Bound k) (schedule : List (Fin k)) :
    (schedule.foldl (fun s i => nativeBump i s) (prepared hk schedule).store).globals = schedule.map global :=
  Proofs.native_count_globals hk schedule

theorem count_globals (hk : Bound k) (schedule : List (Fin k)) :
    (schedule.foldl (fun s i => bump i s) (store hk schedule)).globals = schedule.map (fun i => (global i).toCore) :=
  Proofs.count_globals hk schedule

end
section
open Silmaril.Wasm.Execution.Runtime


theorem zero_schedule (schedule : List (Fin 0)) : schedule = [] :=
  Proofs.zero_schedule schedule

theorem zero_native_instantiation (host : NativeHost 0) :
    V1.Execution.Instantiation host (input 0) (sourceModule (by decide : Bound 0) []) (supplied 0)
      (prepared (by decide : Bound 0) []).store (moduleInstance 0) (.values []) :=
  Proofs.zero_native_instantiation host

theorem zero_finish (host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin 0)) :
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (entry (by decide : Bound 0) [])
      (done (store (by decide : Bound 0) []) (.values [])) (.values []) :=
  Proofs.zero_finish host

theorem zero_function : function (by decide : Bound 0) [] = NopFamily.function 0 :=
  Proofs.zero_function

theorem one_function : function (by decide : Bound 1) [⟨0, by decide⟩] = CallerStart.function :=
  Proofs.one_function

theorem two_function (schedule : List Bool) :
    function (by decide : Bound 2) (schedule.map boolToken) = CallSchedule.function schedule :=
  Proofs.two_function schedule

theorem mixed_tokens_distinct : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ ∧
    (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ :=
  Proofs.mixed_tokens_distinct

theorem native_mixed_word_history : NativeHistory (runtimeHost wordReply) threeBound mixed []
    [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3]
    (nativeBump ⟨0, by decide⟩ (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)))) :=
  Proofs.native_mixed_word_history

theorem native_mixed_word_frame : V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
    (nativeResultFrame (nativeBump ⟨0, by decide⟩ (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store))))
      (.values [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3])) :=
  Proofs.native_mixed_word_frame

theorem native_mixed_token2_seen :
    V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
      (nativeWrap (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)
        (V1.Execution.values [.int .i32 0] ++ .invoke (address (⟨2, by decide⟩ : Fin 3)) :: nativeCalls threeBound [⟨1, by decide⟩, ⟨0, by decide⟩])) :=
  Proofs.native_mixed_token2_seen

theorem native_mixed_token2_reply :
    (nativeBump (⟨0, by decide⟩ : Fin 3) (prepared threeBound mixed).store).globals = [global (⟨0, by decide⟩ : Fin 3)] ∧
    runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store) []
      (.returned (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)) (.values [.int .i32 201])) :=
  Proofs.native_mixed_token2_reply

theorem mixed_word_history : History (updatingReplies wordReply) threeBound mixed []
    [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3]
    (bump ⟨0, by decide⟩ (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))))) :=
  Proofs.mixed_word_history

theorem mixed_word_frame : Silmaril.Wasm.Execution.Core.Steps .spec (updatingHost wordReply) (entry threeBound mixed)
    (resultFrame (bump ⟨0, by decide⟩ (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))))
      (.values [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3])) :=
  Proofs.mixed_word_frame

theorem native_mixed_trap : V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3)
    (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store))) (moduleInstance 3) .trap :=
  Proofs.native_mixed_trap

theorem mixed_trap_finish : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap :=
  Proofs.mixed_trap_finish

theorem final_deletion {k : Nat} (hk : Bound k) (i : Fin k) :
    V1.Execution.Instantiation deletingHost (input k) (sourceModule hk [i]) (supplied k)
      {(prepared hk [i]).store with funcs := []} (moduleInstance k) (.values []) :=
  Proofs.final_deletion hk i

end
end Silmaril.Wasm.V1.SOS.ImportFamily
