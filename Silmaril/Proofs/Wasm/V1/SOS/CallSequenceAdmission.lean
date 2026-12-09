module
public import Silmaril.Wasm.V1.SOS.CallSequence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution Silmaril.Wasm.V1.Validation

theorem calls_typed (k : Nat) (C : Context) (hf : C.funcs[0]? = some ⟨[], []⟩) :
    ExprType C (List.replicate k (.call ⟨0⟩)) [] [] := by
  induction k with
  | zero => exact .nil []
  | succ k ih => exact .cons (.call (ft := ⟨[], []⟩) _ hf) ih

theorem valid (n : Nat) : ModuleValid (sourceModule n) where
  types := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, FuncTypeValid]
  imports := HostStart.valid.imports
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    exact ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], calls_typed n _ rfl⟩
  tables := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  memories := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  globals := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  elements := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  data := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  start := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, StartValid, moduleContext, function, Idx.toNat]
  exports := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  uniqueExports := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule]
  singleTable := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, moduleContext]
  singleMemory := by simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, moduleContext]

theorem imports (n : Nat) : ImportsMatch HostTransport.nativeStore (sourceModule n) [.func ⟨0⟩] :=
  (HostStart.imports_iff _ _).mpr ⟨.host ⟨[], []⟩ (), rfl, rfl⟩

theorem prepare_exact (n : Nat) : prepare? HostTransport.nativeStore (sourceModule n) [.func ⟨0⟩] = some (prepared n) := by
  simp [prepare?, allocate?, sourceModule, CallerStart.sourceModule, HostStart.sourceModule,
    function, importedInstance, addresses, prepared, CallerStart.prepared, CallerStart.instanceFor, Idx.toNat]

theorem bounds (n : Nat) : Silmaril.Wasm.Lime1.Execution.InstantiationBounds HostTransport.limeStore (sourceModule n).toLime := by
  constructor
  · exact CallerTransport.bounds.storeWF
  all_goals simp [sourceModule, CallerStart.sourceModule, HostStart.sourceModule, V1.Module.toLime,
    HostTransport.limeStore, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

open Silmaril.Wasm.Execution.Core
variable {host : Core.HostSemantics Unit}
theorem allocation (n : Nat) : allocModule? HostTransport.coreStore (source n) [.func 0] [] [] [] = some (store n, frame.module) := rfl

theorem instantiate_inv (n : Nat) {c : Core.Config Unit}
    (h : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) : c = entry n := by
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

theorem exists_entry (n : Nat) (host : Core.HostSemantics Unit) : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] (entry n) := by
  have hp := V1.Execution.prepare?_toLime HostTransport.nativeStore (sourceModule n) [.func ⟨0⟩] (prepare_exact n)
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) (bounds n) (valid n).toLime (imports n).toLime hp
  exact instantiate_inv n hc ▸ hc

end Silmaril.Wasm.V1.SOS.CallSequence.Proofs
