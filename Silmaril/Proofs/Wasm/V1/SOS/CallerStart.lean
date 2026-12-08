module

public import Silmaril.Wasm.V1.SOS.CallerStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation
open NopFamily (StepsN)

 theorem valid : ModuleValid sourceModule where
  types := by simp [sourceModule, HostStart.sourceModule, FuncTypeValid]
  imports := HostStart.valid.imports
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    refine ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], ?_⟩
    exact .singleton (.call _ rfl)
  tables := by simp [sourceModule, HostStart.sourceModule]
  memories := by simp [sourceModule, HostStart.sourceModule]
  globals := by simp [sourceModule, HostStart.sourceModule]
  elements := by simp [sourceModule, HostStart.sourceModule]
  data := by simp [sourceModule, HostStart.sourceModule]
  start := by simp [sourceModule, HostStart.sourceModule, StartValid, moduleContext, function, Idx.toNat]
  exports := by simp [sourceModule, HostStart.sourceModule]
  uniqueExports := by simp [sourceModule, HostStart.sourceModule]
  singleTable := by simp [sourceModule, HostStart.sourceModule, moduleContext]
  singleMemory := by simp [sourceModule, HostStart.sourceModule, moduleContext]

 theorem imports_iff {H : Type} (s : Store H) (a : FuncAddr) :
    ImportsMatch s sourceModule [.func a] ↔
      ∃ fn, s.funcs[a.value]? = some fn ∧ fn.type = ⟨[], []⟩ := HostStart.imports_iff s a

 theorem prepare_exact {H : Type} (s : Store H) (a : FuncAddr) :
    prepare? s sourceModule [.func a] = some (prepared s a) := by
  simp [prepare?, allocate?, sourceModule, HostStart.sourceModule, function,
    importedInstance, addresses, prepared, instanceFor, Idx.toNat]

 theorem imported_lookup {H : Type} (s : Store H) (a : FuncAddr) (fn : H)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    (prepared s a).store.funcs[a.value]? = some (.host ⟨[], []⟩ fn) := by
  have ha : a.value < s.funcs.length := (List.getElem?_eq_some_iff.mp hf).1
  simpa [prepared, List.getElem?_append, ha] using hf

 theorem defined_lookup {H : Type} (s : Store H) (a : FuncAddr) :
    (prepared s a).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (instanceFor s a) function) := by simp [prepared]

 theorem invoke_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr) :
    Step host (config s a .invoke) (config s a .call) := by
  simpa [config, wrap, outer, NoStart.initial, prepared, function, values, expression] using
    (Step.invokeWasm (host := host) (prepared s a).store (outer s a) ⟨s.funcs.length⟩
      ⟨[], []⟩ (instanceFor s a) function [] (defined_lookup s a) rfl (by decide))

 theorem call_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr) :
    Step host (config s a .call) (config s a .host) :=
  .frame (.label (.call _ _ ⟨0⟩ a rfl) 0 []) 0 (outer s a)

 theorem parked_step_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (d : Config H) :
    Step host (config s a .host) d ↔
      (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ d = config s a (.labelResult t r)) ∨
      (host fn (prepared s a).store [] .diverged ∧ d = config s a .host) := by
  let c : Runtime.Callout H Instr := ⟨.frame 0 (outer s a) (.label 0 [] .hole), a, ⟨[], []⟩, fn, []⟩
  have hc : CalloutAt (config s a .host) c := ⟨rfl, imported_lookup s a fn hf, rfl⟩
  rw [hc.step_iff, Answer.iff]
  rfl

 theorem label_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (t : Store H) (r : Result) :
    Step host (config s a (.labelResult t r)) (config s a (.frameResult t r)) := by
  cases r with
  | trap => exact .frame (.pure _ _ (.labelTrap 0 [])) 0 (outer s a)
  | values vs => exact .frame (.pure _ _ (.labelDone 0 [] vs)) 0 (outer s a)

 theorem frame_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (t : Store H) (r : Result) (hr : VoidResult r) :
    Step host (config s a (.frameResult t r)) (config s a (.done t r)) := by
  cases r with
  | trap => exact .pure _ _ (.frameTrap 0 (outer s a))
  | values vs => cases hr; exact .pure _ _ (.frameDone 0 (outer s a) [] rfl)

 theorem trace {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (r : Result) (hh : host fn (prepared s a).store [] (.returned t r)) (hr : VoidResult r) :
    StepsN host 5 (config s a .invoke) (config s a (.done t r)) :=
  .cons (invoke_step host s a) (.cons (call_step host s a)
    (.cons ((parked_step_iff host s a fn hf _).mpr (.inl ⟨t, r, hh, rfl⟩))
      (.cons (label_step host s a t r) (.cons (frame_step host s a t r hr) (.refl _)))))
end Silmaril.Wasm.V1.SOS.CallerStart.Proofs
