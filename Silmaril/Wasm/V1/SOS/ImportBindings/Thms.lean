module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Admission
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Execution
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Witness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution V1.Validation
variable {m n : Nat}


theorem token_injective (b : Bindings m n) : Function.Injective (token b) :=
  Proofs.token_injective b

theorem filler_distinct (b : Bindings m n) (j : Fin n) (hj : Filler b j) (i : Fin m) : b.binding j ≠ token b i :=
  Proofs.filler_distinct b j hj i

theorem input_lookup (b : Bindings m n) (j : Fin n) : (input b).funcs[j.val]? = some (.host ⟨[], []⟩ (b.binding j)) :=
  Proofs.input_lookup b j

theorem prepared_lookup (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) (j : Fin n) :
    (prepared b hn schedule).store.funcs[j.val]? = some (.host ⟨[], []⟩ (b.binding j)) :=
  Proofs.prepared_lookup b hn schedule j

theorem start_lookup (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    (prepared b hn schedule).store.funcs[n]? = some (.wasm ⟨[], []⟩ (moduleInstance n) (function hn (physical b schedule))) :=
  Proofs.start_lookup b hn schedule

theorem valid (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) : ModuleValid (sourceModule b hn schedule) :=
  Proofs.valid b hn schedule

theorem imports (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    ImportsMatch (input b) (sourceModule b hn schedule) (supplied n) :=
  Proofs.imports b hn schedule

theorem allocate_exact (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    allocate? (input b) (sourceModule b hn schedule) (supplied n) = some ((prepared b hn schedule).store, moduleInstance n) :=
  Proofs.allocate_exact b hn schedule

theorem prepare_exact (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    prepare? (input b) (sourceModule b hn schedule) (supplied n) = some (prepared b hn schedule) :=
  Proofs.prepare_exact b hn schedule

theorem lookup_of_after {b : Bindings m n} {host : NativeHost n} {hn : Bound n} {schedule : List (Fin m)}
    (h : LookupAfter b host hn schedule) : Lookup b host hn schedule :=
  Proofs.lookup_of_after h

end
section
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n : Nat} {b : Bindings m n} {host : NativeHost n} {hn : Bound n}

/-- Slot-to-address lookup uses the FULL module table, independently of the host-token permutation. -/

theorem module_lookup (b : Bindings m n) (hn : Bound n) (i : Fin m) :
    (nativeFrame n).module.funcs[(index hn (b.slot i)).toNat]? = some (address (b.slot i)) :=
  Proofs.module_lookup b hn i

theorem call_step (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (i : Fin m)
    (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    Step host (body b hn (i :: remaining) p s) (pending b hn i remaining p s) :=
  Proofs.call_step b host hn i remaining p s

theorem pending_return (b : Bindings m n) (hn : Bound n) (i : Fin m) (remaining : List (Fin m))
    (p q : Values) (s t : NativeStore n)
    (hf : s.funcs[(b.slot i).val]? = some (.host ⟨[], []⟩ (token b i)))
    (hr : host (token b i) s [] (.returned t (.values q))) :
    Step host (pending b hn i remaining p s) (body b hn remaining (p ++ q) t) :=
  Proofs.pending_return b hn i remaining p q s t hf hr

theorem initial_body (b : Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) :
    Step host (NoStart.initial (prepared b hn schedule)) (body b hn schedule [] (prepared b hn schedule).store) :=
  Proofs.initial_body b host hn schedule

theorem history_reached {schedule remaining : List (Fin m)} {p : Values} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule remaining p s) :
    Steps host (NoStart.initial (prepared b hn schedule)) (body b hn remaining p s) :=
  Proofs.history_reached hl hh

theorem pending_reached {schedule : List (Fin m)} {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared b hn schedule)) (pending b hn i remaining p s) :=
  Proofs.pending_reached hl hh

theorem history_frame {schedule : List (Fin m)} {p : Values} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule [] p s) :
    Steps host (NoStart.initial (prepared b hn schedule)) (nativeResultFrame s (.values p)) :=
  Proofs.history_frame hl hh

theorem instantiate_values {schedule : List (Fin m)} {s : NativeStore n}
    (hl : Lookup b host hn schedule) (hh : History b host hn schedule [] [] s) :
    Instantiation host (input b) (sourceModule b hn schedule) (supplied n) s (moduleInstance n) (.values []) :=
  Proofs.instantiate_values hl hh

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n : Nat}


theorem runtime_funcs (b : Bindings m n) (reply : Fin n → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m))
    {remaining : List (Fin m)} {p : Values} {s : NativeStore n}
    (hh : History b (runtimeHost reply) hn schedule remaining p s) : s.funcs = (prepared b hn schedule).store.funcs :=
  Proofs.runtime_funcs b reply hn schedule hh

theorem runtime_lookup (b : Bindings m n) (reply : Fin n → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m)) :
    Lookup b (runtimeHost reply) hn schedule :=
  Proofs.runtime_lookup b reply hn schedule

theorem empty_prefix_history (b : Bindings m n) (hn : Bound n) (part remaining : List (Fin m)) :
    History b (runtimeHost emptyReply) hn (part ++ remaining) remaining []
      (part.foldl (fun s i => nativeBump (token b i) s) (prepared b hn (part ++ remaining)).store) :=
  Proofs.empty_prefix_history b hn part remaining

theorem empty_prefix_reached (b : Bindings m n) (hn : Bound n) (part remaining : List (Fin m)) :
    Steps (runtimeHost emptyReply) (NoStart.initial (prepared b hn (part ++ remaining)))
      (body b hn remaining [] (part.foldl (fun s i => nativeBump (token b i) s) (prepared b hn (part ++ remaining)).store)) :=
  Proofs.empty_prefix_reached b hn part remaining

theorem empty_instantiation (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    Instantiation (runtimeHost emptyReply) (input b) (sourceModule b hn schedule) (supplied n)
      (schedule.foldl (fun s i => nativeBump (token b i) s) (prepared b hn schedule).store) (moduleInstance n) (.values []) :=
  Proofs.empty_instantiation b hn schedule

end
section
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution


theorem first_word_history (b : Bindings 2 4) : History b (runtimeHost wordReply) fourBound schedule [1, 0] [word b 0 0] (first b) :=
  Proofs.first_word_history b

theorem middle_pending (b : Bindings 2 4) : Steps (runtimeHost wordReply) (NoStart.initial (prepared b fourBound schedule))
    (pending b fourBound 1 [0] [word b 0 0] (first b)) :=
  Proofs.middle_pending b

theorem middle_lookup (b : Bindings 2 4) : (first b).funcs[(b.slot 1).val]? = some (.host ⟨[], []⟩ (token b 1)) :=
  Proofs.middle_lookup b

theorem middle_return (b : Bindings 2 4) : Step (runtimeHost wordReply)
    (pending b fourBound 1 [0] [word b 0 0] (first b))
    (body b fourBound [0] [word b 0 0, word b 1 1] (second b)) :=
  Proofs.middle_return b

theorem word_history (b : Bindings 2 4) : History b (runtimeHost wordReply) fourBound schedule [] (raw b) (third b) :=
  Proofs.word_history b

theorem word_frame (b : Bindings 2 4) : Steps (runtimeHost wordReply) (NoStart.initial (prepared b fourBound schedule))
    (nativeResultFrame (third b) (.values (raw b))) :=
  Proofs.word_frame b

theorem success (b : Bindings 2 4) : Instantiation (runtimeHost emptyReply) (input b) (sourceModule b fourBound schedule)
    (supplied 4) (third b) (moduleInstance 4) (.values []) :=
  Proofs.success b

theorem identity_prepared : prepared identityBindings fourBound schedule = ImportFamily.prepared fourBound (physical sparse schedule) :=
  Proofs.identity_prepared

theorem same_physical_module : sourceModule sparse fourBound schedule = sourceModule identityBindings fourBound schedule :=
  Proofs.same_physical_module

theorem exact_stores : (third sparse).globals.map GlobalInst.value = [.int .i32 10, .int .i32 11, .int .i32 10] ∧
    (third identityBindings).globals.map GlobalInst.value = [.int .i32 13, .int .i32 10, .int .i32 13] ∧
    (third sparse).funcs = (seed sparse).funcs ∧ (third identityBindings).funcs = (seed identityBindings).funcs :=
  Proofs.exact_stores

theorem exact_raw : raw sparse = [.int .i32 0, .int .i32 101, .int .i32 2] ∧
    raw identityBindings = [.int .i32 300, .int .i32 1, .int .i32 302] :=
  Proofs.exact_raw

theorem input_not_identity : input sparse ≠ ImportFamily.input 4 :=
  Proofs.input_not_identity

theorem fillers : Filler sparse 1 ∧ Filler sparse 2 ∧
    (seed sparse).funcs[1]? = some (.host ⟨[], []⟩ (2 : Fin 4)) ∧
    (seed sparse).funcs[2]? = some (.host ⟨[], []⟩ (3 : Fin 4)) :=
  Proofs.fillers

end
end Silmaril.Wasm.V1.SOS.ImportBindings
