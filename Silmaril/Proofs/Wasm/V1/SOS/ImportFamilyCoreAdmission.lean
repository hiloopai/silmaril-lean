module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyAdmission
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
variable {k : Nat}

theorem input_wf : Silmaril.Wasm.Lime1.Execution.StoreWF ((input k).mapCode V1.Func.toLime) := by
  constructor
  · intro i t m c hf
    simp only [input, Silmaril.Wasm.Execution.Runtime.Store.mapCode, List.map_ofFn, List.getElem?_ofFn] at hf
    split at hf <;> simp_all [Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode]
  · simp [input, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

theorem bounds (hk : Bound k) (schedule : List (Fin k)) :
    Silmaril.Wasm.Lime1.Execution.InstantiationBounds ((input k).mapCode V1.Func.toLime) (sourceModule hk schedule).toLime := by
  constructor
  · exact input_wf
  all_goals simp [sourceModule, V1.Module.toLime, input, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

theorem core_supplied_parts :
    Core.ExternAddr.funcs (coreSupplied k) = List.ofFn (fun i : Fin k => i.val) ∧
    Core.ExternAddr.tags (coreSupplied k) = [] ∧ Core.ExternAddr.globals (coreSupplied k) = [] ∧
    Core.ExternAddr.mems (coreSupplied k) = [] ∧ Core.ExternAddr.tables (coreSupplied k) = [] := by
  have aux : ∀ xs : List (Fin k),
      Core.ExternAddr.funcs (xs.map (fun i => .func i.val)) = xs.map Fin.val ∧
      Core.ExternAddr.tags (xs.map (fun i => .func i.val)) = [] ∧
      Core.ExternAddr.globals (xs.map (fun i => .func i.val)) = [] ∧
      Core.ExternAddr.mems (xs.map (fun i => .func i.val)) = [] ∧
      Core.ExternAddr.tables (xs.map (fun i => .func i.val)) = [] := by
    intro xs
    induction xs with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons i rest ih => simpa [Core.ExternAddr.funcs, Core.ExternAddr.tags, Core.ExternAddr.globals,
        Core.ExternAddr.mems, Core.ExternAddr.tables] using ih
  simpa only [coreSupplied, List.ofFn_eq_map] using aux (List.finRange k)

theorem allocation (hk : Bound k) (schedule : List (Fin k)) :
    Core.allocModule? ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) [] [] [] =
      some (store hk schedule, (moduleInstance k).toCore) := by
  simp [Core.allocModule?, source, sourceModule, V1.Module.toLime, Lime1.Module.toCore,
    core_supplied_parts.1, core_supplied_parts.2.1, core_supplied_parts.2.2.1,
    core_supplied_parts.2.2.2.1, core_supplied_parts.2.2.2.2,
    input, Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.Store.toCore,
    store, prepared, moduleInstance, Silmaril.Wasm.Execution.Runtime.ModuleInst.toCore,
    List.map_append, List.map_ofFn]
  simp [Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.toCore,
    Silmaril.Wasm.Execution.Runtime.ModuleInst.toCore, List.map_append, List.map_ofFn]
  rfl

theorem supplied_toCore : (supplied k).map Silmaril.Wasm.Execution.Runtime.ExternVal.toCore = coreSupplied k := by
  simp only [supplied, coreSupplied, List.map_ofFn]
  rfl

theorem instantiate_inv (hk : Bound k) (schedule : List (Fin k)) {host : Core.HostSemantics (Fin k)} {c : Core.Config (Fin k)}
    (h : Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) : c = entry hk schedule := by
  obtain ⟨s₁, s₂, s₃, s₄, f₁, f₂, f₃, valsG, refsT, refsE, mi, hg, ht, he, ha, hc⟩ := h.run
  change Core.EvalGlobals _ _ _ _ [] [] _ _ _ at hg
  cases hg
  change Core.EvalExprs _ _ _ _ [] _ _ _ at ht
  cases ht
  change Core.EvalExprss _ _ _ _ [] _ _ _ at he
  cases he
  rw [allocation] at ha
  cases ha
  exact hc

theorem exists_entry (hk : Bound k) (schedule : List (Fin k)) (host : Core.HostSemantics (Fin k)) :
    Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) (entry hk schedule) := by
  have hp := V1.Execution.prepare?_toLime (input k) (sourceModule hk schedule) (supplied k) (prepare_exact hk schedule)
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) (bounds hk schedule) (valid hk schedule).toLime (imports hk schedule).toLime hp
  rw [supplied_toCore] at hc
  exact instantiate_inv hk schedule hc ▸ hc
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
