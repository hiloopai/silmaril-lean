module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution Silmaril.Wasm.V1.Validation
variable {k : Nat}

theorem index_roundtrip (hk : Bound k) (i : Fin k) : (index hk i).toNat = i.val := rfl
theorem start_roundtrip (hk : Bound k) : (startIndex hk).toNat = k := rfl
theorem index_injective (hk : Bound k) : Function.Injective (index hk) := by
  intro i j h
  have hh := congrArg (fun x : FuncIdx => x.toNat) h
  exact Fin.ext hh
theorem address_injective : Function.Injective (@address k) := by
  intro i j h
  exact Fin.ext (congrArg Addr.value h)
theorem input_length : (input k).funcs.length = k := by simp [input]
theorem supplied_length : (supplied k).length = k := by simp [supplied]
theorem declarations_length : (declarations k).length = k := by simp [declarations]
theorem supplied_lookup (i : Fin k) : (supplied k)[i.val]? = some (.func (address i)) := by simp [supplied, i.isLt]
theorem allocated_length (hk : Bound k) (schedule : List (Fin k)) : (prepared hk schedule).store.funcs.length = k+1 := by
  simp [prepared, input]
theorem allocated_count_bound (hk : Bound k) : k+1 ≤ 2^32 := Nat.succ_le_of_lt hk
theorem host_injective : Function.Injective (fun i : Fin k => (.host ⟨[], []⟩ i : Silmaril.Wasm.Execution.Runtime.FuncInst V1.Func (Fin k))) := by
  intro i j h
  cases h
  rfl

theorem input_lookup (i : Fin k) : (input k).funcs[i.val]? = some (.host ⟨[], []⟩ i) := by
  simp [input, i.isLt]
theorem module_lookup (hk : Bound k) (i : Fin k) :
    (moduleInstance k).funcs[(index hk i).toNat]? = some (address i) := by
  rw [index_roundtrip, moduleInstance, List.getElem?_append_left (by simp)]
  simp [i.isLt]
theorem module_start_lookup : (moduleInstance k).funcs[k]? = some ⟨k⟩ := by
  simp [moduleInstance]

theorem context_funcs (hk : Bound k) (schedule : List (Fin k)) :
    (moduleContext (sourceModule hk schedule)).funcs = List.replicate (k+1) ⟨[], []⟩ := by
  simp [moduleContext, sourceModule, declarations, function, List.ofFn_eq_map,
    List.filterMap_map, Idx.toNat, List.replicate_succ']

theorem calls_typed (hk : Bound k) (schedule : List (Fin k)) (C : Context)
    (hf : ∀ i, C.funcs[(index hk i).toNat]? = some ⟨[], []⟩) :
    ExprType C (schedule.map (fun i => .call (index hk i))) [] [] := by
  induction schedule with
  | nil => exact .nil []
  | cons i rest ih => exact .cons (.call (ft := ⟨[], []⟩) _ (hf i)) ih

theorem valid (hk : Bound k) (schedule : List (Fin k)) : ModuleValid (sourceModule hk schedule) where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by
    intro imp hi
    simp only [sourceModule, declarations, List.mem_ofFn] at hi
    obtain ⟨i, rfl⟩ := hi
    exact ⟨.func ⟨[], []⟩, rfl, by simp [ExternTypeValid, FuncTypeValid]⟩
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    refine ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], calls_typed hk schedule _ ?_⟩
    intro i
    change (moduleContext (sourceModule hk schedule)).funcs[(index hk i).toNat]? = _
    rw [context_funcs, index_roundtrip]
    simp [Nat.lt_succ_of_lt i.isLt]
  tables := by simp [sourceModule]
  memories := by simp [sourceModule]
  globals := by simp [sourceModule]
  elements := by simp [sourceModule]
  data := by simp [sourceModule]
  start := by
    change StartValid (moduleContext (sourceModule hk schedule)) (some (startIndex hk))
    simp [StartValid, context_funcs, start_roundtrip]
  exports := by simp [sourceModule]
  uniqueExports := by simp [sourceModule]
  singleTable := by simp [sourceModule, moduleContext, declarations, List.ofFn_eq_map, List.filterMap_map]
  singleMemory := by simp [sourceModule, moduleContext, declarations, List.ofFn_eq_map, List.filterMap_map]

theorem imports (hk : Bound k) (schedule : List (Fin k)) : ImportsMatch (input k) (sourceModule hk schedule) (supplied k) := by
  have aux : ∀ xs : List (Fin k), List.Forall₂
      (fun (imp : V1.Import) e => ∃ et, importType? [⟨[], []⟩] imp.desc = some et ∧ ExternMatches (input k) e et)
      (xs.map (fun i => ⟨"env", toString i.val, .func ⟨0⟩⟩)) (xs.map (fun i => .func (address i))) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons i rest ih => exact .cons ⟨.func ⟨[], []⟩, rfl, .func _ (.host ⟨[], []⟩ i) _ (input_lookup i) rfl⟩ ih
  simpa only [ImportsMatch, sourceModule, declarations, supplied, List.ofFn_eq_map] using aux (List.finRange k)

theorem importedInstance_eq : importedInstance (supplied k) = {funcs := List.ofFn (fun i : Fin k => address i)} := by
  simp [importedInstance, supplied, List.ofFn_eq_map, List.filterMap_map]

theorem allocate_exact (hk : Bound k) (schedule : List (Fin k)) :
    allocate? (input k) (sourceModule hk schedule) (supplied k) = some ((prepared hk schedule).store, moduleInstance k) := by
  simp [allocate?, importedInstance_eq, sourceModule, input, function, prepared, moduleInstance, addresses, Idx.toNat]

theorem prepare_exact (hk : Bound k) (schedule : List (Fin k)) :
    prepare? (input k) (sourceModule hk schedule) (supplied k) = some (prepared hk schedule) := by
  unfold prepare?
  rw [allocate_exact]
  simp [sourceModule, prepared, start_roundtrip, module_start_lookup]
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
