module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution Silmaril.Wasm.V1.Validation

theorem calls_typed (schedule : List Bool) (C : Context)
    (hf : ∀ b, C.funcs[(index b).toNat]? = some ⟨[], []⟩) :
    ExprType C (schedule.map (fun b => .call (index b))) [] [] := by
  induction schedule with
  | nil => exact .nil []
  | cons b rest ih => exact .cons (.call (ft := ⟨[], []⟩) _ (hf b)) ih

theorem valid (schedule : List Bool) : ModuleValid (sourceModule schedule) where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by
    intro i hi
    simp only [sourceModule, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact ⟨.func ⟨[], []⟩, rfl, by simp [ExternTypeValid, FuncTypeValid]⟩
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    exact ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], calls_typed schedule _ (by intro b; cases b <;> rfl)⟩
  tables := by simp [sourceModule]
  memories := by simp [sourceModule]
  globals := by simp [sourceModule]
  elements := by simp [sourceModule]
  data := by simp [sourceModule]
  start := by simp [sourceModule, StartValid, moduleContext, function, Idx.toNat]
  exports := by simp [sourceModule]
  uniqueExports := by simp [sourceModule]
  singleTable := by simp [sourceModule, moduleContext]
  singleMemory := by simp [sourceModule, moduleContext]

theorem imports (schedule : List Bool) : ImportsMatch input (sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] :=
  .cons ⟨.func ⟨[], []⟩, rfl, .func _ (.host ⟨[], []⟩ false) _ rfl rfl⟩
    (.cons ⟨.func ⟨[], []⟩, rfl, .func _ (.host ⟨[], []⟩ true) _ rfl rfl⟩ .nil)

theorem prepare_exact (schedule : List Bool) : prepare? input (sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] = some (prepared schedule) := by
  simp [prepare?, allocate?, sourceModule, function, importedInstance, addresses, prepared, moduleInstance, input, Idx.toNat]

theorem bounds (schedule : List Bool) : Silmaril.Wasm.Lime1.Execution.InstantiationBounds
    (input.mapCode V1.Func.toLime) (sourceModule schedule).toLime := by
  have hwf : Silmaril.Wasm.Lime1.Execution.StoreWF (input.mapCode V1.Func.toLime) := by
    constructor
    · intro i t m c h
      cases i with
      | zero => simp [input, Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode] at h
      | succ i => cases i <;> simp [input, Silmaril.Wasm.Execution.Runtime.Store.mapCode, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode] at h
    · simp [input, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
  constructor
  · exact hwf
  all_goals simp [sourceModule, V1.Module.toLime, input, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

open Silmaril.Wasm.Execution.Core
variable {host : Core.HostSemantics Bool}
theorem allocation (schedule : List Bool) : allocModule? (input.mapCode V1.Func.toLime).toCore
    (source schedule) [.func 0, .func 1] [] [] [] = some (store schedule, frame.module) := rfl

theorem instantiate_inv (schedule : List Bool) {c : Core.Config Bool}
    (h : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) : c = entry schedule := by
  obtain ⟨s₁, s₂, s₃, s₄, f₁, f₂, f₃, valsG, refsT, refsE, mi, hg, ht, he, ha, hc⟩ := h.run
  change EvalGlobals _ _ _ _ [] [] _ _ _ at hg
  cases hg
  change EvalExprs _ _ _ _ [] _ _ _ at ht
  cases ht
  change EvalExprss _ _ _ _ [] _ _ _ at he
  cases he
  rw [allocation] at ha
  cases ha
  exact hc

theorem exists_entry (schedule : List Bool) (host : Core.HostSemantics Bool) :
    Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] (entry schedule) := by
  have hp := V1.Execution.prepare?_toLime input (sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] (prepare_exact schedule)
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) (bounds schedule) (valid schedule).toLime (imports schedule).toLime hp
  exact instantiate_inv schedule hc ▸ hc
end Silmaril.Wasm.V1.SOS.CallSchedule.Proofs
