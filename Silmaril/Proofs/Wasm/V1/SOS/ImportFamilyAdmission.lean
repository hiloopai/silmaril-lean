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
theorem input_lookup (i : Fin k) : (input k).funcs[i.val]? = some (.host ⟨[], []⟩ i) := by
  simp [input, i.isLt]
theorem module_lookup (hk : Bound k) (i : Fin k) :
    (moduleInstance k).funcs[(index hk i).toNat]? = some (address i) := by
  rw [index_roundtrip, moduleInstance, List.getElem?_append_left (by simp)]
  simp [i.isLt]
theorem module_start_lookup : (moduleInstance k).funcs[k]? = some ⟨k⟩ := by
  simp [moduleInstance]
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
