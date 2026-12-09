module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Thms
import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Tests
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

-- Empty schedule still invokes the defined void start k, even at k=0.
example : (prepared (by decide : Bound 0) []).start = [.invoke ⟨0⟩] := rfl
example : Instantiation noHostCalls (input 0) (sourceModule (by decide : Bound 0) []) (supplied 0)
    (prepared (by decide : Bound 0) []).store (moduleInstance 0) (.values []) :=
  (absent_instantiation_iff _ _).mpr ⟨rfl, rfl, rfl, rfl⟩
example : Instantiation (runtimeHost emptyReply) (input 1)
    (sourceModule (by decide : Bound 1) [⟨0, by decide⟩]) (supplied 1)
    (nativeBump ⟨0, by decide⟩ (prepared (by decide : Bound 1) [⟨0, by decide⟩]).store)
    (moduleInstance 1) (.values []) :=
  (runtime_instantiation_iff emptyReply _ _).mpr ⟨rfl, .values (.values .initial ⟨rfl, rfl⟩), rfl⟩
-- k=2 start index is 2, not the schedule length 3; no body/module/store identification.
example : (prepared (by decide : Bound 2) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]).start = [.invoke ⟨2⟩] := rfl
example : Instantiation (runtimeHost emptyReply) (input 2)
    (sourceModule (by decide : Bound 2) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (supplied 2)
    (nativeBump ⟨1, by decide⟩ (nativeBump ⟨0, by decide⟩ (nativeBump ⟨1, by decide⟩
      (prepared (by decide : Bound 2) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]).store)))
    (moduleInstance 2) (.values []) :=
  (runtime_instantiation_iff emptyReply _ _).mpr
    ⟨rfl, .values (.values (q := []) (.values (q := []) (.values (q := []) .initial ⟨rfl, rfl⟩) ⟨rfl, rfl⟩) ⟨rfl, rfl⟩), rfl⟩

example : (prepared threeBound mixed).start = [.invoke ⟨3⟩] := rfl
example : mixed.length = 4 := rfl
example : rawFinal = [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3] := rfl
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
    (nativeResultFrame fourth (.values rawFinal)) := word_raw_frame
example {host : NativeHost 3} {d : V1.Execution.Config (Fin 3)} :
    ¬ Step host (nativeResultFrame fourth (.values rawFinal)) d := raw_frame_blocked (by decide)
-- The universal result exclusion uses arbitrary native-Step necessity, separately from the raw frame witness.
example {t : NativeStore 3} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (runtimeHost wordReply) (input 3) (sourceModule threeBound mixed) (supplied 3) t m r :=
  mixed_word_no_instantiation
example : Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed) (supplied 3)
    fourth (moduleInstance 3) (.values []) := success_native_finish
example : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) := trap_middle_pending
example : Step (runtimeHost thirdTrapReply) (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) := trap_raw_step
-- Two different genuinely partial cleanup rules, retaining prefix or tail, with the same exact native poststore.
example : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) := trap_partial_prefix_reached
example : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix [] third) := trap_partial_tail_reached
example : Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3)
    third (moduleInstance 3) .trap := trap_native_finish
example : third.globals.map GlobalInst.value = [.int .i32 10, .int .i32 12, .int .i32 11] := rfl
example : fourth.globals.map GlobalInst.value = [.int .i32 10, .int .i32 12, .int .i32 11, .int .i32 10] := rfl

-- An enabled actual native D self-step is admitted by the finite invariant. No no-D/global observation inference.
example : Step (withD (runtimeHost wordReply)) (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second)
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) := withD_raw_self_step
example : ∃ c : Control 3, parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second = config threeBound mixed c ∧
    Admitted (nativeReplies (runtimeHost wordReply)) threeBound mixed c := withD_raw_delay_classified
example {t : NativeStore 3} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (withD (runtimeHost wordReply)) (input 3) (sourceModule threeBound mixed) (supplied 3) t m r :=
  withD_no_supported_finish
example : Steps noHostCalls (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨0, by decide⟩ [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [] (prepared threeBound mixed).store) :=
  absent_pending _ _ _
example {d : V1.Execution.Config (Fin 3)} : ¬ Step noHostCalls
    (parked threeBound ⟨0, by decide⟩ [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [] (prepared threeBound mixed).store) d :=
  absent_parked_no_step _ _ _
example {k : Nat} (hk : Bound k) (i : Fin k) : ResultPolicy (nativeReplies deletingHost) hk [i]
    {(prepared hk [i]).store with funcs := []} (.values []) := final_deletion_classified hk i

-- Every arbitrary native final endpoint remains exact in the native representation.
example {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)} {r : NativeResult}
    (hs : Steps host (NoStart.initial (prepared hk schedule)) d) (hc : d.code = result r) :
    ∃ t, ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r ∧ d = nativeDone t r := finishes_only ha hl hs hc
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Tests
