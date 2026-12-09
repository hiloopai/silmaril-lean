module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Thms
import Silmaril.Wasm.V1.SOS.ImportBindings.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings.Tests
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution

-- The old family ALREADY permits this physical schedule; its table is still contiguous.
example : physical sparse schedule = [3, 0, 3] := rfl
example : prepared identityBindings fourBound schedule = ImportFamily.prepared fourBound [3, 0, 3] := identity_prepared
example : sourceModule sparse fourBound schedule = ImportFamily.sourceModule fourBound [3, 0, 3] := rfl
example : sourceModule sparse fourBound schedule = sourceModule identityBindings fourBound schedule := same_physical_module
example : (sourceModule sparse fourBound schedule).imports.length = 4 := rfl
example : (sourceModule sparse fourBound schedule).start.map (fun x => x.toNat) = some 4 := rfl
example : (prepared sparse fourBound schedule).start = [.invoke ⟨4⟩] := rfl
example : schedule.length = 3 := rfl
example : (supplied 4) = [.func ⟨0⟩, .func ⟨1⟩, .func ⟨2⟩, .func ⟨3⟩] := rfl
example : (moduleInstance 4).funcs[3]? = some ⟨3⟩ := rfl
example : (moduleInstance 4).funcs[4]? = some ⟨4⟩ := rfl

-- NEW: actual host token at address3 is0, not3. Fillers are present and distinctly bound.
example : token sparse 0 = 0 ∧ token sparse 1 = 1 := ⟨rfl, rfl⟩
example : input sparse ≠ ImportFamily.input 4 := input_not_identity
example : (seed sparse).funcs[3]? = some (.host ⟨[], []⟩ (0 : Fin 4)) := prepared_lookup sparse fourBound schedule 3
example : Filler sparse 1 ∧ Filler sparse 2 := ⟨fillers.1, fillers.2.1⟩
example : (seed sparse).funcs[1]? = some (.host ⟨[], []⟩ (2 : Fin 4)) := fillers.2.2.1
example : (seed sparse).funcs[2]? = some (.host ⟨[], []⟩ (3 : Fin 4)) := fillers.2.2.2
example : prepare? (input sparse) (sourceModule sparse fourBound schedule) (supplied 4) = some (prepared sparse fourBound schedule) := prepare_exact _ _ _
example : V1.Validation.ModuleValid (sourceModule sparse fourBound schedule) := valid _ _ _
example : ImportsMatch (input sparse) (sourceModule sparse fourBound schedule) (supplied 4) := imports _ _ _

-- Actual native call through slot3 invokes ADDRESS3, while its actual host reply is from TOKEN0.
example : Step (runtimeHost wordReply) (body sparse fourBound schedule [] (seed sparse))
    (pending sparse fourBound 0 [1, 0] [] (seed sparse)) := call_step _ _ _ _ _ _ _
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared sparse fourBound schedule))
    (pending sparse fourBound 0 [1, 0] [] (seed sparse)) := pending_reached (runtime_lookup _ _ _ _) .initial
example : Step (runtimeHost wordReply) (pending sparse fourBound 0 [1, 0] [] (seed sparse))
    (body sparse fourBound [1, 0] [.int .i32 0] (first sparse)) :=
  pending_return _ _ _ _ [] [.int .i32 0] _ _ (prepared_lookup sparse fourBound schedule 3) ⟨rfl, rfl⟩
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared sparse fourBound schedule))
    (pending sparse fourBound 1 [0] [.int .i32 0] (first sparse)) := middle_pending sparse
example : (first sparse).funcs[0]? = some (.host ⟨[], []⟩ (1 : Fin 4)) := middle_lookup sparse
example : Step (runtimeHost wordReply) (pending sparse fourBound 1 [0] [.int .i32 0] (first sparse))
    (body sparse fourBound [0] [.int .i32 0, .int .i32 101] (second sparse)) := middle_return sparse

-- SAME physical module/supplied addresses/host semantics: genuinely different raw results and stores.
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared sparse fourBound schedule))
    (nativeResultFrame (third sparse) (.values [.int .i32 0, .int .i32 101, .int .i32 2])) := word_frame sparse
example : Steps (runtimeHost wordReply) (NoStart.initial (prepared identityBindings fourBound schedule))
    (nativeResultFrame (third identityBindings) (.values [.int .i32 300, .int .i32 1, .int .i32 302])) := word_frame identityBindings
example : (third sparse).globals.map GlobalInst.value = [.int .i32 10, .int .i32 11, .int .i32 10] := exact_stores.1
example : (third identityBindings).globals.map GlobalInst.value = [.int .i32 13, .int .i32 10, .int .i32 13] := exact_stores.2.1
example : Instantiation (runtimeHost emptyReply) (input sparse) (sourceModule sparse fourBound schedule) (supplied 4)
    (third sparse) (moduleInstance 4) (.values []) := success sparse
example : Instantiation (runtimeHost emptyReply) (input identityBindings) (sourceModule identityBindings fourBound schedule) (supplied 4)
    (third identityBindings) (moduleInstance 4) (.values []) := success identityBindings

-- Cardinalities are not identified. All-filler empty schedules still start at full table length.
example : Instantiation (runtimeHost emptyReply) (input (⟨Fin.elim0, by intro i; exact Fin.elim0 i, Equiv.refl _⟩ : Bindings 0 1))
    (sourceModule (⟨Fin.elim0, by intro i; exact Fin.elim0 i, Equiv.refl _⟩ : Bindings 0 1) (by decide) [])
    (supplied 1) (prepared (⟨Fin.elim0, by intro i; exact Fin.elim0 i, Equiv.refl _⟩ : Bindings 0 1) (by decide) []).store
    (moduleInstance 1) (.values []) := empty_instantiation _ _ []
end Silmaril.Wasm.V1.SOS.ImportBindings.Tests
