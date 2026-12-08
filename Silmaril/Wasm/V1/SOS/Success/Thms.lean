module
public import Silmaril.Wasm.V1.SOS.Success.Defs
import Silmaril.Proofs.Wasm.V1.SOS.Success

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Success
open Silmaril.Wasm.Execution.Core

/-- Empty native values map to empty Core values, empty admin code, then returns []. -/
theorem representations : nativeResult.toCore = coreResult ∧ coreResult.toAdmin = [] ∧
    coreResult.toBehaviour = observation := ⟨rfl, rfl, rfl⟩

theorem allocation (H : Type) (n : Nat) : allocModule? ({} : Store H) (source n) [] [] [] [] =
    some ((entry H n).store, (entry H n).frame.module) := Proofs.allocation H n

theorem instantiate_inv {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) : c = entry H n := Proofs.instantiate_inv h

theorem exists_entry (H : Type) (n : Nat) :
    Instantiate .spec Reflection.targetHost {} (source n) [] (entry H n) := Proofs.exists_entry H n

/-- Every admitted actual entry is characterized, and admission is non-vacuous. -/
theorem instantiate_iff (H : Type) (n : Nat) (c : Config H) :
    Instantiate .spec Reflection.targetHost {} (source n) [] c ↔ c = entry H n :=
  ⟨instantiate_inv, fun h => h.symm ▸ exists_entry H n⟩

/-- Every actual Core Step decreases the residual rank, including both successful cleanup steps. -/
theorem descent {H : Type} {n : Nat} {p : Phase} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n p) d) :
    ∃ q, d = config H n q ∧ rank n q < rank n p := Proofs.descent h

theorem reachable {H : Type} {n : Nat} {c : Config H}
    (h : Steps .spec Reflection.targetHost (entry H n) c) :
    ∃ p, c = config H n p ∧ rank n p ≤ n+4 := Proofs.reachable h

/-- Actual infinite traces excluded by well-founded rank, not by a successful finite witness. -/
theorem no_divergence (H : Type) (n : Nat) (p : Phase) :
    ¬ Diverges .spec Reflection.targetHost (config H n p) := Proofs.no_divergence H n p

theorem trace (H : Type) (n : Nat) :
    Entry.Finishes .spec Reflection.targetHost (entry H n) (config H n .done) coreResult := Proofs.trace H n

/-- Exhaustive finite Core result theorem, including exclusion of nonempty values, trap and throw. -/
theorem result_iff (H : Type) (n : Nat) (r : Result) :
    (∃ d, Entry.Finishes .spec Reflection.targetHost (entry H n) d r) ↔ r = coreResult := Proofs.result_iff H n r

theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec Reflection.targetHost (entry H n) ↔ b = observation := Proofs.behaviour_iff H n b

theorem behaviours_eq (H : Type) (n : Nat) :
    behavioursOf .spec Reflection.targetHost (entry H n) = {observation} := Proofs.behaviours_eq H n

/-- Exact successful public observation set for ALL actual admitted Core Instantiate entries. -/
theorem instantiated_behaviours {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    behavioursOf .spec Reflection.targetHost c = {observation} := Proofs.instantiated_behaviours h

theorem instantiated_no_divergence {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    ¬ Diverges .spec Reflection.targetHost c := by
  rw [instantiate_inv h]
  exact no_divergence H n .start

/-- Finite target result reflection to the earlier genuine native nop-only instantiation. -/
theorem native_result_iff (H : Type) (n : Nat) (r : Silmaril.Wasm.Execution.Runtime.Result) :
    (∃ d, Entry.Finishes .spec Reflection.targetHost (entry H n) d r.toCore) ↔
      V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls ({} : V1.Execution.Store H)
        (NopFamily.sourceModule n) [] (NopFamily.prepared ({} : V1.Execution.Store H) n).store
        (NopFamily.prepared ({} : V1.Execution.Store H) n).module r := Proofs.native_result_iff H n r

theorem instantiated_native_result_iff {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c)
    (r : Silmaril.Wasm.Execution.Runtime.Result) :
    (∃ d, Entry.Finishes .spec Reflection.targetHost c d r.toCore) ↔
      V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls ({} : V1.Execution.Store H)
        (NopFamily.sourceModule n) [] (NopFamily.prepared ({} : V1.Execution.Store H) n).store
        (NopFamily.prepared ({} : V1.Execution.Store H) n).module r := by
  rw [instantiate_inv h]
  exact native_result_iff H n r
end Silmaril.Wasm.V1.SOS.Success
