module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution V1.Validation
variable {m n l : Nat}

theorem target_injective (a : Layout m n l) : Function.Injective (target a) :=
  ImportFamily.address_injective.comp (a.location_injective.comp a.slot_injective)
theorem supplied_address_injective (a : Layout m n l) : Function.Injective (fun j => address (a.location j)) :=
  ImportFamily.address_injective.comp a.location_injective
theorem token_injective (a : Layout m n l) : Function.Injective (token a) :=
  a.binding.injective.comp (a.location_injective.comp a.slot_injective)
theorem input_length (a : Layout m n l) : (input a).funcs.length = l := by simp [input]
theorem input_lookup (a : Layout m n l) (j : Fin l) : (input a).funcs[j.val]? = some (.host ⟨[], []⟩ (a.binding j)) := by simp [input]
theorem prepared_lookup (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) (j : Fin l) :
    (prepared a hn schedule).store.funcs[j.val]? = some (.host ⟨[], []⟩ (a.binding j)) := by
  change ((input a).funcs ++ _)[j.val]? = _
  rw [List.getElem?_append_left (by simp [input])]
  exact input_lookup a j

theorem module_lookup (a : Layout m n l) (hn : Bound n) (j : Fin n) :
    (inst a).funcs[(index hn j).toNat]? = some (address (a.location j)) := by
  change (List.ofFn (fun j : Fin n => address (a.location j)) ++ _)[j.val]? = _
  rw [List.getElem?_append_left (by simp)]
  simp

theorem start_index_lookup (a : Layout m n l) : (inst a).funcs[n]? = some ⟨l⟩ := by simp [inst]
theorem start_address_lookup (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    (prepared a hn schedule).store.funcs[l]? = some (.wasm ⟨[], []⟩ (inst a) (function hn (physical a schedule))) := by
  change ((input a).funcs ++ _)[l]? = _
  simp [input]
theorem allocated_length (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    (prepared a hn schedule).store.funcs.length = l + 1 := by simp [prepared, input]
theorem allocated_count_bound (hl : Bound l) : l + 1 ≤ 2 ^ 32 := hl

theorem fresh_not_imported (a : Layout m n l) (j : Fin n) : (address (a.location j)).value < l := (a.location j).isLt

theorem imported_exact (a : Layout m n l) : importedInstance (supplied a) = {funcs := List.ofFn (fun j : Fin n => address (a.location j))} := by
  simp [importedInstance, supplied, List.ofFn_eq_map, List.filterMap_map]

theorem valid (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : ModuleValid (sourceModule a hn schedule) :=
  ImportFamily.valid hn (physical a schedule)

theorem imports (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : ImportsMatch (input a) (sourceModule a hn schedule) (supplied a) := by
  have aux : ∀ xs : List (Fin n), List.Forall₂
      (fun (imp : V1.Import) e => ∃ et, importType? [⟨[], []⟩] imp.desc = some et ∧ ExternMatches (input a) e et)
      (xs.map (fun j => ⟨"env", toString j.val, .func ⟨0⟩⟩)) (xs.map (fun j => .func (address (a.location j)))) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons j rest ih => exact .cons ⟨.func ⟨[], []⟩, rfl, .func _ (.host ⟨[], []⟩ (a.binding (a.location j))) _ (input_lookup a (a.location j)) rfl⟩ ih
  simpa only [ImportsMatch, sourceModule, ImportFamily.sourceModule, declarations, supplied, List.ofFn_eq_map] using aux (List.finRange n)

theorem allocate_exact (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    allocate? (input a) (sourceModule a hn schedule) (supplied a) = some ((prepared a hn schedule).store, inst a) := by
  simp [allocate?, imported_exact, sourceModule, ImportFamily.sourceModule, input, function, prepared, inst, addresses, Idx.toNat]

theorem prepare_exact (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    prepare? (input a) (sourceModule a hn schedule) (supplied a) = some (prepared a hn schedule) := by
  unfold prepare?
  rw [allocate_exact]
  simp [sourceModule, ImportFamily.sourceModule, prepared, start_roundtrip, start_index_lookup]

theorem identity_input (b : ImportBindings.Bindings m n) : input (ofBindings b) = ImportBindings.input b := rfl
theorem identity_supplied (b : ImportBindings.Bindings m n) : supplied (ofBindings b) = ImportFamily.supplied n := rfl
theorem identity_prepared (b : ImportBindings.Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    prepared (ofBindings b) hn schedule = ImportBindings.prepared b hn schedule := rfl
theorem identity_module (b : ImportBindings.Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    sourceModule (ofBindings b) hn schedule = ImportBindings.sourceModule b hn schedule := rfl
theorem identity_body (b : ImportBindings.Bindings m n) (hn : Bound n) (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    body (ofBindings b) hn remaining p s = ImportBindings.body b hn remaining p s := rfl
theorem identity_pending (b : ImportBindings.Bindings m n) (hn : Bound n) (i : Fin m) (remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    pending (ofBindings b) hn i remaining p s = ImportBindings.pending b hn i remaining p s := rfl
theorem identity_history (b : ImportBindings.Bindings m n) (host : NativeHost n) (hn : Bound n)
    (schedule remaining : List (Fin m)) (p : Values) (s : NativeStore n) :
    History (ofBindings b) host hn schedule remaining p s ↔ ImportBindings.History b host hn schedule remaining p s := Iff.rfl
theorem identity_lookup (b : ImportBindings.Bindings m n) (host : NativeHost n) (hn : Bound n) (schedule : List (Fin m)) :
    Lookup (ofBindings b) host hn schedule ↔ ImportBindings.Lookup b host hn schedule := Iff.rfl
end Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
