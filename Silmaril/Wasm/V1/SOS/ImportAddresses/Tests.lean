module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Thms
import Silmaril.Wasm.V1.SOS.ImportAddresses.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses.Tests
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution

-- Same checked module body; actual supplied addresses, extent, and instance map differ.
example : physical exampleLayout schedule = [3, 0, 3] := rfl
example : sourceModule exampleLayout ImportBindings.fourBound schedule = ImportFamily.sourceModule ImportBindings.fourBound [3, 0, 3] := rfl
example : (sourceModule exampleLayout ImportBindings.fourBound schedule).imports.length = 4 := rfl
example : (sourceModule exampleLayout ImportBindings.fourBound schedule).start.map (fun x => x.toNat) = some 4 := rfl
example : (input exampleLayout).funcs.length = 6 := input_length _
example : supplied exampleLayout = [.func ⟨4⟩, .func ⟨1⟩, .func ⟨5⟩, .func ⟨2⟩] := rfl
example : (supplied exampleLayout).Nodup := by decide
example : (inst exampleLayout).funcs = [⟨4⟩, ⟨1⟩, ⟨5⟩, ⟨2⟩, ⟨6⟩] := rfl
example : (inst exampleLayout).funcs[4]? = some ⟨6⟩ := start_index_lookup _
example : (prepared exampleLayout ImportBindings.fourBound schedule).start = [.invoke ⟨6⟩] := rfl
example : (seed exampleLayout).funcs.length = 7 := allocated_length _ _ _
example : 7 ≤ 2 ^ 32 := allocated_count_bound (by decide : Bound 6)
example : (seed exampleLayout).funcs[6]? = some (.wasm ⟨[], []⟩ (inst exampleLayout)
    (function ImportBindings.fourBound [3, 0, 3])) := start_address_lookup _ _ _
-- In particular, treating start INDEX4 as ADDRESS4 would find a HOST, not the start definition.
example : (seed exampleLayout).funcs[4]? = some (.host ⟨[], []⟩ (0 : Fin 6)) := prepared_lookup _ _ _ 4
example : allocate? (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule) (supplied exampleLayout) =
    some ((prepared exampleLayout ImportBindings.fourBound schedule).store, inst exampleLayout) := allocate_exact _ _ _
example : prepare? (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule) (supplied exampleLayout) =
    some (prepared exampleLayout ImportBindings.fourBound schedule) := prepare_exact _ _ _
example : ImportsMatch (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule) (supplied exampleLayout) := imports _ _ _

-- Actual first route is module slot3 → ADDRESS2 → HOST TOKEN4. None of these is identified.
example : exampleLayout.slot 0 = 3 ∧ target exampleLayout 0 = ⟨2⟩ ∧ token exampleLayout 0 = 4 := ⟨rfl, rfl, rfl⟩
example : (inst exampleLayout).funcs[(index ImportBindings.fourBound 3).toNat]? = some ⟨2⟩ := module_lookup _ _ 3
example : (seed exampleLayout).funcs[2]? = some (.host ⟨[], []⟩ (4 : Fin 6)) := prepared_lookup _ _ _ 2
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout)) := head_pending _
example : (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout)).code =
    [.frame 0 (frame exampleLayout) [.label 0 [] (.invoke ⟨2⟩ :: nativeCalls ImportBindings.fourBound [0, 3])]] := rfl
example : Step (runtimeHost wordReply) (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout))
    (body exampleLayout ImportBindings.fourBound [1, 0] [.int .i32 400] (first exampleLayout)) := head_return _
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (pending exampleLayout ImportBindings.fourBound 1 [0] [.int .i32 400] (first exampleLayout)) := middle_pending _
example : target exampleLayout 1 = ⟨4⟩ ∧ token exampleLayout 1 = 0 := ⟨rfl, rfl⟩
example : Step (runtimeHost wordReply) (pending exampleLayout ImportBindings.fourBound 1 [0] [.int .i32 400] (first exampleLayout))
    (body exampleLayout ImportBindings.fourBound [0] [.int .i32 400, .int .i32 1] (second exampleLayout)) := middle_return _
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (resultFrame exampleLayout (third exampleLayout) [.int .i32 400, .int .i32 1, .int .i32 402]) := word_frame _
example : Instantiation (runtimeHost emptyReply) (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule)
    (supplied exampleLayout) (third exampleLayout) (inst exampleLayout) (.values []) := success _
example : (third exampleLayout).globals.map GlobalInst.value = [.int .i32 14, .int .i32 10, .int .i32 14] := exact_stores.2.2.1

-- Actual unused preexisting addresses are outside the ENTIRE supplied image, not just unscheduled imports.
example : Unused exampleLayout 0 ∧ Unused exampleLayout 3 := ⟨unused_addresses.1, unused_addresses.2.1⟩
example : .func ⟨0⟩ ∉ supplied exampleLayout ∧ .func ⟨3⟩ ∉ supplied exampleLayout := by decide
example : (seed exampleLayout).funcs[0]? = some (.host ⟨[], []⟩ (2 : Fin 6)) := unused_addresses.2.2.1
example : (seed exampleLayout).funcs[3]? = some (.host ⟨[], []⟩ (5 : Fin 6)) := unused_addresses.2.2.2
example : (third exampleLayout).funcs[0]? = some (.host ⟨[], []⟩ (2 : Fin 6)) := unused_addresses.2.2.1
example : (third exampleLayout).funcs[3]? = some (.host ⟨[], []⟩ (5 : Fin 6)) := unused_addresses.2.2.2

-- Identity specialization is EXACTLY #10138, including native stores, preparation and histories.
example (b : ImportBindings.Bindings 2 4) : prepared (ofBindings b) ImportBindings.fourBound schedule =
    ImportBindings.prepared b ImportBindings.fourBound schedule := identity_prepared _ _ _
example (b : ImportBindings.Bindings 2 4) : supplied (ofBindings b) = ImportFamily.supplied 4 := identity_supplied _
example (b : ImportBindings.Bindings 2 4) (host : NativeHost 4) :
    Lookup (ofBindings b) host ImportBindings.fourBound schedule ↔ ImportBindings.Lookup b host ImportBindings.fourBound schedule := identity_lookup _ _ _ _

-- Empty module import table does NOT force fresh start address0 in a nonempty store.
def emptyLayout : Layout 0 0 1 := ⟨Fin.elim0, by intro i; exact Fin.elim0 i, Fin.elim0, by intro i; exact Fin.elim0 i, Equiv.refl _⟩
example : (sourceModule emptyLayout (by decide) []).start.map (fun x => x.toNat) = some 0 := rfl
example : (prepared emptyLayout (by decide) []).start = [.invoke ⟨1⟩] := rfl
example : Instantiation (runtimeHost emptyReply) (input emptyLayout) (sourceModule emptyLayout (by decide) []) (supplied emptyLayout)
    (prepared emptyLayout (by decide) []).store (inst emptyLayout) (.values []) := empty_instantiation _ _ []
end Silmaril.Wasm.V1.SOS.ImportAddresses.Tests
