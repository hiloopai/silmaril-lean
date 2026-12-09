module

public import Silmaril.Wasm.V1.SOS.NopFamily.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopFamily.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation

 theorem erase {H : Type} {host : HostSemantics H} {n : Nat} {a b : Config H}
    (h : StepsN host n a b) : Steps host a b := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact h.steps.trans ih

 theorem trans {H : Type} {host : HostSemantics H} {n m : Nat} {a b c : Config H}
    (h : StepsN host n a b) (g : StepsN host m b c) : StepsN host (n + m) a c := by
  induction h with
  | refl => simpa using g
  | cons h _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using StepsN.cons h (ih g)

 theorem map {H : Type} {host : HostSemantics H} {n : Nat} {a b : Config H}
    (h : StepsN host n a b) (F : Config H → Config H)
    (hf : ∀ {x y}, Step host x y → Step host (F x) (F y)) : StepsN host n (F a) (F b) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (hf h) ih

 theorem nops {H : Type} (host : HostSemantics H) (s : Store H) (f : Frame)
    (tail : List Admin) (n : Nat) :
    StepsN host n ⟨s, f, expression (List.replicate n .nop) ++ tail⟩ ⟨s, f, tail⟩ := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact .cons (by simpa [expression, values, List.replicate_succ] using
      (Step.context (Step.pure (host := host) s f .nop) []
        (expression (List.replicate n .nop) ++ tail))) ih

 theorem nop_body_typed (n : Nat) (C : Context) :
    ExprType C (List.replicate n .nop) [] [] := by
  induction n with
  | zero => exact .nil []
  | succ n ih => exact .cons .nop ih

 theorem valid (n : Nat) : ModuleValid (sourceModule n) where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by simp [sourceModule]
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    exact ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], nop_body_typed n _⟩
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
    | zero => cases h; exact .frame (.pure _ _ (.labelDone 0 [] [])) 0 (outer s)
    | succ k =>
      cases h
      exact .frame (.label (by simpa [config, expression, values, List.replicate_succ] using
        (Step.context (Step.pure (host := host) (prepared s n).store (outer s) .nop) []
          (expression (List.replicate k .nop)))) 0 []) 0 (outer s)
  | frame => cases h; exact .pure _ _ (.frameDone 0 (outer s) [] rfl)
  | done => cases h

 theorem body_trace {H : Type} (host : HostSemantics H) (s : Store H) (n k : Nat) :
    StepsN host (k + 2) (config s n (.body k)) (config s n .done) := by
  have hb := map (nops host (prepared s n).store (outer s) [] k)
    (fun c => (⟨c.store, outer s, [.frame 0 c.frame [.label 0 [] c.code]]⟩ : Config H))
    (fun h => Step.frame (Step.label h 0 []) 0 (outer s))
  have hb' : StepsN host k (config s n (.body k)) (config s n (.body 0)) := by
    simpa [config, expression] using hb
  exact trans hb' (.cons (advance_step host s n (p := .body 0) rfl)
    (.cons (advance_step host s n (p := .frame) rfl) (.refl _)))

 theorem trace {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    StepsN host (n + 3) (NoStart.initial (prepared s n)) (config s n .done) :=
  .cons (advance_step host s n (p := .invoke) rfl) (body_trace host s n n)

 theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (n fuel : Nat)
    (p : Phase) : Steps host (config s n p) (config s n (run n fuel p).1) := by
  induction fuel generalizing p with
  | zero => exact .refl
  | succ fuel ih =>
    simp only [run]
    cases h : advance n p with
    | none => exact .refl
    | some q => exact (advance_step host s n h).steps.trans (ih q)

 theorem body_return (n k extra : Nat) :
    run n (k + 3 + extra) (.body k) = (.done, .returned) := by
  induction k with
  | zero =>
    have he : 0 + 3 + extra = ((extra + 1) + 1) + 1 := by omega
    rw [he]
    rfl
  | succ k ih =>
    have he : k + 1 + 3 + extra = (k + 3 + extra) + 1 := by omega
    rw [he, run, advance]
    exact ih

 theorem run_return (n extra : Nat) : run n (n + 4 + extra) .invoke = (.done, .returned) := by
  have he : n + 4 + extra = (n + 3 + extra) + 1 := by omega
  rw [he, run, advance]
  exact body_return n n extra

 theorem body_prefix (n used remaining : Nat) :
    run n used (.body (used + remaining)) = (.body remaining, .fuelLimit) := by
  induction used with
  | zero => simp [run]
  | succ used ih =>
    have he : used + 1 + remaining = (used + remaining) + 1 := by omega
    rw [he, run, advance]
    exact ih

 theorem run_prefix (n used : Nat) (hu : used ≤ n) :
    run n (used + 1) .invoke = (.body (n - used), .fuelLimit) := by
  rw [run, advance]
  have h := body_prefix n used (n - used)
  simpa [Nat.add_sub_of_le hu] using h

 theorem body_limit (n k : Nat) : run n (k + 2) (.body k) = (.done, .fuelLimit) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

 theorem run_limit (n : Nat) : run n (n + 3) .invoke = (.done, .fuelLimit) :=
  body_limit n n

 theorem instantiated {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Instantiation host s (sourceModule n) [] (prepared s n).store (prepared s n).module
      (.values []) := by
  refine ⟨valid n, ?_, prepared s n, prepare_exact s n, rfl, ?_⟩
  · simp [ImportsMatch, sourceModule]
  · exact erase (trace host s n)
end Silmaril.Wasm.V1.SOS.NopFamily.Proofs
