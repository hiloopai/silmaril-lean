module

public import Silmaril.Wasm.V1.SOS.TrapStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.TrapStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation
open NopFamily (StepsN)

 theorem typed (n : Nat) (C : Context) :
    ExprType C (List.replicate n .nop ++ [.unreachable]) [] [] := by
  induction n with
  | zero => exact .singleton (.unreachable [] [])
  | succ n ih => exact .cons .nop ih

 theorem valid (n : Nat) : ModuleValid (sourceModule n) where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by simp [sourceModule]
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    exact ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], typed n _⟩
  tables := by simp [sourceModule]
  memories := by simp [sourceModule]
  globals := by simp [sourceModule]
  elements := by simp [sourceModule]
  data := by simp [sourceModule]
  start := by simp [sourceModule, StartValid, moduleContext, function, importedGlobals, Idx.toNat]
  exports := by simp [sourceModule]
  uniqueExports := by simp [sourceModule]
  singleTable := by simp [moduleContext, sourceModule]
  singleMemory := by simp [moduleContext, sourceModule]

 theorem prepare_exact {H : Type} (s : Store H) (n : Nat) :
    prepare? s (sourceModule n) [] = some (prepared s n) := by
  simp [prepare?, allocate?, sourceModule, function, importedInstance, addresses,
    prepared, instanceFor, Idx.toNat]

 theorem advance_step {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    {p q : Phase} (h : advance n p = some q) : Step host (config s n p) (config s n q) := by
  cases p with
  | invoke =>
    cases h
    have hf : (prepared s n).store.funcs[s.funcs.length]? =
        some (.wasm ⟨[], []⟩ (instanceFor s) (function n)) := by simp [prepared]
    simpa [config, NoStart.initial, outer, prepared, instanceFor, function, values] using
      (Step.invokeWasm (host := host) (prepared s n).store (outer s) ⟨s.funcs.length⟩
        ⟨[], []⟩ (instanceFor s) (function n) [] hf rfl (by decide))
  | body k =>
    cases k with
    | zero => cases h; exact .frame (.label (.pure _ _ .unreachable) 0 []) 0 (outer s)
    | succ k =>
      cases h
      exact .frame (.label (by simpa [config, expression, values, List.replicate_succ] using
        (Step.context (Step.pure (host := host) (prepared s n).store (outer s) .nop) []
          (expression (List.replicate k .nop ++ [.unreachable])))) 0 []) 0 (outer s)
  | labelTrap => cases h; exact .frame (.pure _ _ (.labelTrap 0 [])) 0 (outer s)
  | frameTrap => cases h; exact .pure _ _ (.frameTrap 0 (outer s))
  | done => cases h

 theorem body_trace {H : Type} (host : HostSemantics H) (s : Store H) (n k : Nat) :
    StepsN host (k + 3) (config s n (.body k)) (config s n .done) := by
  induction k with
  | zero =>
    exact .cons (advance_step host s n (p := .body 0) rfl)
      (.cons (advance_step host s n (p := .labelTrap) rfl)
        (.cons (advance_step host s n (p := .frameTrap) rfl) (.refl _)))
  | succ k ih => exact .cons (advance_step host s n (p := .body (k+1)) rfl) ih

 theorem trace {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    StepsN host (n + 4) (NoStart.initial (prepared s n)) (config s n .done) :=
  .cons (advance_step host s n (p := .invoke) rfl) (body_trace host s n n)

 theorem instantiated {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Instantiation host s (sourceModule n) [] (prepared s n).store (prepared s n).module .trap := by
  refine ⟨valid n, ?_, prepared s n, prepare_exact s n, rfl, ?_⟩
  · simp [ImportsMatch, sourceModule]
  · exact (trace host s n).erase
end Silmaril.Wasm.V1.SOS.TrapStart.Proofs
