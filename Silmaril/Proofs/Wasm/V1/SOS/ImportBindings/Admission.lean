module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution V1.Validation
variable {m n : Nat}

theorem token_injective (b : Bindings m n) : Function.Injective (token b) := b.binding.injective.comp b.slot_injective

theorem filler_distinct (b : Bindings m n) (j : Fin n) (hj : Filler b j) (i : Fin m) : b.binding j ≠ token b i := by
  intro h
  exact hj i (b.binding.injective h).symm

theorem input_lookup (b : Bindings m n) (j : Fin n) : (input b).funcs[j.val]? = some (.host ⟨[], []⟩ (b.binding j)) := by
  simp [input]

theorem prepared_lookup (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) (j : Fin n) :
    (prepared b hn schedule).store.funcs[j.val]? = some (.host ⟨[], []⟩ (b.binding j)) := by
  change ((input b).funcs ++ _)[j.val]? = _
  rw [List.getElem?_append_left (by simp [input])]
  exact input_lookup b j

theorem start_lookup (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    (prepared b hn schedule).store.funcs[n]? = some (.wasm ⟨[], []⟩ (moduleInstance n) (function hn (physical b schedule))) := by
  change ((input b).funcs ++ _)[n]? = _
  simp [input]

theorem valid (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) : ModuleValid (sourceModule b hn schedule) :=
  ImportFamily.valid hn (physical b schedule)

theorem imports (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    ImportsMatch (input b) (sourceModule b hn schedule) (supplied n) := by
  have aux : ∀ xs : List (Fin n), List.Forall₂
      (fun (imp : V1.Import) e => ∃ et, importType? [⟨[], []⟩] imp.desc = some et ∧ ExternMatches (input b) e et)
      (xs.map (fun j => ⟨"env", toString j.val, .func ⟨0⟩⟩)) (xs.map (fun j => .func (address j))) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons j rest ih => exact .cons ⟨.func ⟨[], []⟩, rfl, .func _ (.host ⟨[], []⟩ (b.binding j)) _ (input_lookup b j) rfl⟩ ih
  simpa only [ImportsMatch, sourceModule, ImportFamily.sourceModule, declarations, supplied, List.ofFn_eq_map] using aux (List.finRange n)

theorem allocate_exact (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    allocate? (input b) (sourceModule b hn schedule) (supplied n) = some ((prepared b hn schedule).store, moduleInstance n) := by
  simp [allocate?, importedInstance_eq, sourceModule, ImportFamily.sourceModule, input, function, prepared, moduleInstance, addresses, Idx.toNat]

theorem prepare_exact (b : Bindings m n) (hn : Bound n) (schedule : List (Fin m)) :
    prepare? (input b) (sourceModule b hn schedule) (supplied n) = some (prepared b hn schedule) := by
  unfold prepare?
  rw [allocate_exact]
  simp [sourceModule, ImportFamily.sourceModule, prepared, start_roundtrip, module_start_lookup]

theorem lookup_of_after {b : Bindings m n} {host : NativeHost n} {hn : Bound n} {schedule : List (Fin m)}
    (h : LookupAfter b host hn schedule) : Lookup b host hn schedule := by
  intro i remaining p s hh
  cases hh with
  | initial => exact prepared_lookup b hn _ (b.slot i)
  | values prior hr => exact h _ _ _ _ _ _ _ prior hr
end Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
