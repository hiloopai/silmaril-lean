module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Admission
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Execution
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Witness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution V1.Validation
variable {m n l : Nat}


theorem target_injective (a : Layout m n l) : Function.Injective (target a) :=
  Proofs.target_injective a

theorem supplied_address_injective (a : Layout m n l) : Function.Injective (fun j => address (a.location j)) :=
  Proofs.supplied_address_injective a

theorem token_injective (a : Layout m n l) : Function.Injective (token a) :=
  Proofs.token_injective a

theorem input_length (a : Layout m n l) : (input a).funcs.length = l :=
  Proofs.input_length a

theorem input_lookup (a : Layout m n l) (j : Fin l) : (input a).funcs[j.val]? = some (.host ⟨[], []⟩ (a.binding j)) :=
  Proofs.input_lookup a j

theorem prepared_lookup (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) (j : Fin l) :
    (prepared a hn schedule).store.funcs[j.val]? = some (.host ⟨[], []⟩ (a.binding j)) :=
  Proofs.prepared_lookup a hn schedule j

theorem module_lookup (a : Layout m n l) (hn : Bound n) (j : Fin n) :
    (inst a).funcs[(index hn j).toNat]? = some (address (a.location j)) :=
  Proofs.module_lookup a hn j

theorem start_index_lookup (a : Layout m n l) : (inst a).funcs[n]? = some ⟨l⟩ :=
  Proofs.start_index_lookup a

theorem start_address_lookup (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    (prepared a hn schedule).store.funcs[l]? = some (.wasm ⟨[], []⟩ (inst a) (function hn (physical a schedule))) :=
  Proofs.start_address_lookup a hn schedule

theorem allocated_length (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    (prepared a hn schedule).store.funcs.length = l + 1 :=
  Proofs.allocated_length a hn schedule

theorem allocated_count_bound (hl : Bound l) : l + 1 ≤ 2 ^ 32 :=
  Proofs.allocated_count_bound hl

theorem fresh_not_imported (a : Layout m n l) (j : Fin n) : (address (a.location j)).value < l :=
  Proofs.fresh_not_imported a j

theorem imported_exact (a : Layout m n l) : importedInstance (supplied a) = {funcs := List.ofFn (fun j : Fin n => address (a.location j))} :=
  Proofs.imported_exact a

theorem valid (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : ModuleValid (sourceModule a hn schedule) :=
  Proofs.valid a hn schedule

theorem imports (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : ImportsMatch (input a) (sourceModule a hn schedule) (supplied a) :=
  Proofs.imports a hn schedule

theorem allocate_exact (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    allocate? (input a) (sourceModule a hn schedule) (supplied a) = some ((prepared a hn schedule).store, inst a) :=
  Proofs.allocate_exact a hn schedule

theorem prepare_exact (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    prepare? (input a) (sourceModule a hn schedule) (supplied a) = some (prepared a hn schedule) :=
  Proofs.prepare_exact a hn schedule

theorem identity_input (b : ImportBindings.Bindings m n) : input (ofBindings b) = ImportBindings.input b :=
  Proofs.identity_input b

theorem identity_supplied (b : ImportBindings.Bindings m n) : supplied (ofBindings b) = ImportFamily.supplied n :=
  Proofs.identity_supplied b

theorem identity_prepared (b : ImportBindings.Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    prepared (ofBindings b) hn schedule = ImportBindings.prepared b hn schedule :=
  Proofs.identity_prepared b hn schedule

theorem identity_module (b : ImportBindings.Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    sourceModule (ofBindings b) hn schedule = ImportBindings.sourceModule b hn schedule :=
  Proofs.identity_module b hn schedule

theorem identity_body (b : ImportBindings.Bindings m n) (hn : Bound n) (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    body (ofBindings b) hn remaining p s = ImportBindings.body b hn remaining p s :=
  Proofs.identity_body b hn remaining p s

theorem identity_pending (b : ImportBindings.Bindings m n) (hn : Bound n) (i : Fin m) (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    pending (ofBindings b) hn i remaining p s = ImportBindings.pending b hn i remaining p s :=
  Proofs.identity_pending b hn i remaining p s

theorem identity_history (b : ImportBindings.Bindings m n) (host : NativeHost n) (hn : Bound n)
    (schedule remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    History (ofBindings b) host hn schedule remaining p s ↔ ImportBindings.History b host hn schedule remaining p s :=
  Proofs.identity_history b host hn schedule remaining p s

theorem identity_lookup (b : ImportBindings.Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) :
    Lookup (ofBindings b) host hn schedule ↔ ImportBindings.Lookup b host hn schedule :=
  Proofs.identity_lookup b host hn schedule

end
section
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat} {a : Layout m n l} {host : NativeHost l} {hn : Bound n}


theorem call_step (a : Layout m n l) (host : NativeHost l) (hn : Bound n) (i : Fin m)
    (remaining : List (Fin m)) (p : Values) (s : NativeStore l) :
    Step host (body a hn (i :: remaining) p s) (pending a hn i remaining p s) :=
  Proofs.call_step a host hn i remaining p s

theorem pending_return (a : Layout m n l) (hn : Bound n) (i : Fin m) (remaining : List (Fin m))
    (p q : Values) (s t : NativeStore l)
    (hf : s.funcs[(target a i).value]? = some (.host ⟨[], []⟩ (token a i)))
    (hr : host (token a i) s [] (.returned t (.values q))) :
    Step host (pending a hn i remaining p s) (body a hn remaining (p ++ q) t) :=
  Proofs.pending_return a hn i remaining p q s t hf hr

theorem initial_body (a : Layout m n l) (host : NativeHost l) (hn : Bound n) (schedule : List (Fin m)) :
    Step host (NoStart.initial (prepared a hn schedule)) (body a hn schedule [] (prepared a hn schedule).store) :=
  Proofs.initial_body a host hn schedule

theorem history_reached {schedule remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule remaining p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (body a hn remaining p s) :=
  Proofs.history_reached hl hh

theorem pending_reached {schedule : List (Fin m)} {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (pending a hn i remaining p s) :=
  Proofs.pending_reached hl hh

theorem history_frame {schedule : List (Fin m)} {p : Values} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule [] p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (resultFrame a s p) :=
  Proofs.history_frame hl hh

theorem instantiate_values {schedule : List (Fin m)} {s : NativeStore l}
    (hl : Lookup a host hn schedule) (hh : History a host hn schedule [] [] s) :
    Instantiation host (input a) (sourceModule a hn schedule) (supplied a) s (inst a) (.values []) :=
  Proofs.instantiate_values hl hh

end
section
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat}


theorem runtime_funcs (a : Layout m n l) (reply : Fin l → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m))
    {remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hh : History a (runtimeHost reply) hn schedule remaining p s) : s.funcs = (prepared a hn schedule).store.funcs :=
  Proofs.runtime_funcs a reply hn schedule hh

theorem runtime_lookup (a : Layout m n l) (reply : Fin l → Nat → NativeResult) (hn : Bound n) (schedule : List (Fin m)) :
    Lookup a (runtimeHost reply) hn schedule :=
  Proofs.runtime_lookup a reply hn schedule

theorem empty_prefix_history (a : Layout m n l) (hn : Bound n) (part remaining : List (Fin m)) :
    History a (runtimeHost emptyReply) hn (part ++ remaining) remaining []
      (part.foldl (fun s i => nativeBump (token a i) s) (prepared a hn (part ++ remaining)).store) :=
  Proofs.empty_prefix_history a hn part remaining

theorem empty_instantiation (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    Instantiation (runtimeHost emptyReply) (input a) (sourceModule a hn schedule) (supplied a)
      (schedule.foldl (fun s i => nativeBump (token a i) s) (prepared a hn schedule).store) (inst a) (.values []) :=
  Proofs.empty_instantiation a hn schedule

end
section
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution


theorem head_pending (a : Layout 2 4 6) : Steps (runtimeHost wordReply)
    (NoStart.initial (prepared a ImportBindings.fourBound schedule)) (pending a ImportBindings.fourBound 0 [1, 0] [] (seed a)) :=
  Proofs.head_pending a

theorem head_return (a : Layout 2 4 6) : Step (runtimeHost wordReply)
    (pending a ImportBindings.fourBound 0 [1, 0] [] (seed a))
    (body a ImportBindings.fourBound [1, 0] [word a 0 0] (first a)) :=
  Proofs.head_return a

theorem first_history (a : Layout 2 4 6) : History a (runtimeHost wordReply) ImportBindings.fourBound schedule [1, 0] [word a 0 0] (first a) :=
  Proofs.first_history a

theorem middle_pending (a : Layout 2 4 6) : Steps (runtimeHost wordReply) (NoStart.initial (prepared a ImportBindings.fourBound schedule))
    (pending a ImportBindings.fourBound 1 [0] [word a 0 0] (first a)) :=
  Proofs.middle_pending a

theorem middle_return (a : Layout 2 4 6) : Step (runtimeHost wordReply)
    (pending a ImportBindings.fourBound 1 [0] [word a 0 0] (first a))
    (body a ImportBindings.fourBound [0] [word a 0 0, word a 1 1] (second a)) :=
  Proofs.middle_return a

theorem word_history (a : Layout 2 4 6) : History a (runtimeHost wordReply) ImportBindings.fourBound schedule [] (raw a) (third a) :=
  Proofs.word_history a

theorem word_frame (a : Layout 2 4 6) : Steps (runtimeHost wordReply) (NoStart.initial (prepared a ImportBindings.fourBound schedule))
    (resultFrame a (third a) (raw a)) :=
  Proofs.word_frame a

theorem success (a : Layout 2 4 6) : Instantiation (runtimeHost emptyReply) (input a) (sourceModule a ImportBindings.fourBound schedule)
    (supplied a) (third a) (inst a) (.values []) :=
  Proofs.success a

theorem unused_addresses : Unused exampleLayout 0 ∧ Unused exampleLayout 3 ∧
    (seed exampleLayout).funcs[0]? = some (.host ⟨[], []⟩ (2 : Fin 6)) ∧
    (seed exampleLayout).funcs[3]? = some (.host ⟨[], []⟩ (5 : Fin 6)) :=
  Proofs.unused_addresses

theorem exact_stores : (first exampleLayout).globals.map GlobalInst.value = [.int .i32 14] ∧
    (second exampleLayout).globals.map GlobalInst.value = [.int .i32 14, .int .i32 10] ∧
    (third exampleLayout).globals.map GlobalInst.value = [.int .i32 14, .int .i32 10, .int .i32 14] ∧
    (third exampleLayout).funcs = (seed exampleLayout).funcs :=
  Proofs.exact_stores

theorem exact_raw : raw exampleLayout = [.int .i32 400, .int .i32 1, .int .i32 402] :=
  Proofs.exact_raw

end
end Silmaril.Wasm.V1.SOS.ImportAddresses
