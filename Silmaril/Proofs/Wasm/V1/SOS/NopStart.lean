module

public import Silmaril.Wasm.V1.SOS.NopStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation

 theorem valid : ModuleValid sourceModule where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by simp [sourceModule]
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    exact ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], .singleton .nop⟩
  tables := by simp [sourceModule]
  memories := by simp [sourceModule]
  globals := by simp [sourceModule]
  elements := by simp [sourceModule]
  data := by simp [sourceModule]
  start := by simp [sourceModule, StartValid, moduleContext, function, importedGlobals, Idx.toNat]
  exports := by simp [sourceModule]
  uniqueExports := by simp [sourceModule]
  singleTable := by decide
  singleMemory := by decide

 theorem prepare_exact {H : Type} (s : Store H) :
    prepare? s sourceModule [] = some (prepared s) := by
  simp [prepare?, allocate?, sourceModule, function, importedInstance, addresses,
    prepared, instanceFor, Idx.toNat]

 theorem invoke_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 0) (state s 1) := by
  have hf : (prepared s).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (instanceFor s) function) := by simp [prepared]
  simpa [state, NoStart.initial, outer, prepared, instanceFor, function,
    values, expression] using
    (Step.invokeWasm (host := host) (prepared s).store (outer s) ⟨s.funcs.length⟩
      ⟨[], []⟩ (instanceFor s) function [] hf rfl (by decide))

 theorem nop_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 1) (state s 2) :=
  .frame (.label (.pure _ _ .nop) 0 []) 0 (outer s)

 theorem label_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 2) (state s 3) :=
  .frame (.pure _ _ (.labelDone 0 [] [])) 0 (outer s)

 theorem frame_step {H : Type} (host : HostSemantics H) (s : Store H) :
    Step host (state s 3) (state s 4) :=
  .pure _ _ (.frameDone 0 (outer s) [] rfl)

 theorem trace_prefix {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Steps host (state s 0) (state s n) := by
  have h1 := (invoke_step host s).steps
  have h2 := h1.trans (nop_step host s).steps
  have h3 := h2.trans (label_step host s).steps
  have h4 := h3.trans (frame_step host s).steps
  rcases n with _ | _ | _ | _ | n
  · exact .refl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

 theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (fuel : Nat) :
    Steps host (NoStart.initial (prepared s)) (run fuel s).1 := by
  unfold run
  split
  · exact trace_prefix host s fuel
  · exact trace_prefix host s 4

 theorem instantiated {H : Type} (host : HostSemantics H) (s : Store H) :
    Instantiation host s sourceModule [] (prepared s).store (prepared s).module
      (.values []) := by
  refine ⟨valid, ?_, prepared s, prepare_exact s, rfl, ?_⟩
  · simp [ImportsMatch, sourceModule]
  · exact trace_prefix host s 4
end Silmaril.Wasm.V1.SOS.NopStart.Proofs
