module
public import Silmaril.Wasm.V1.SOS.Instantiated.Defs
import Silmaril.Proofs.Wasm.V1.SOS.Instantiated

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Instantiated
open Silmaril.Wasm.Execution.Core

/-- Real allocation computes to exactly the mapped prepared store and module in this family. -/
theorem allocation (H : Type) (n : Nat) :
    allocModule? ({} : Store H) (source n) [] [] [] [] =
      some ((entry H n).store, (entry H n).frame.module) := Proofs.allocation H n

/-- Exhaustive inversion of every actual Instantiate entry, not just the bridge-selected witness. -/
theorem instantiate_inv {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) : c = entry H n :=
  Proofs.instantiate_inv h

/-- Admission/validation existence comes from the genuine existing instantiation bridge. -/
theorem exists_entry (H : Type) (n : Nat) :
    Instantiate .spec Reflection.targetHost {} (source n) [] (entry H n) := Proofs.exists_entry H n

theorem instantiate_iff (H : Type) (n : Nat) (c : Config H) :
    Instantiate .spec Reflection.targetHost {} (source n) [] c ↔ c = entry H n :=
  Proofs.instantiate_iff H n c

/-- Instantiation starts before the actual module-index call resolves to mapped invocation. -/
theorem entry_step (H : Type) (n : Nat) :
    Step .spec Reflection.targetHost (entry H n) (Reflection.entry H n) := Proofs.entry_step H n

/-- All actual first steps agree; a forward witness alone would not suffice for termination. -/
theorem successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (entry H n) d) : d = Reflection.entry H n :=
  Proofs.successor h

/-- Finished paths from either entry have exactly the same possible final target states/results. -/
theorem finishes_iff (H : Type) (n : Nat) (d : Config H) (r : Result) :
    Entry.Finishes .spec Reflection.targetHost (entry H n) d r ↔
      Entry.Finishes .spec Reflection.targetHost (Reflection.entry H n) d r :=
  Proofs.finishes_iff H n d r

/-- Actual infinite traces are excluded by the forced first step and #10018's residual rank. -/
theorem no_divergence (H : Type) (n : Nat) :
    ¬ Diverges .spec Reflection.targetHost (entry H n) := Proofs.no_divergence H n

theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec Reflection.targetHost (entry H n) ↔ b = .traps := Proofs.behaviour_iff H n b

theorem behaviours_eq (H : Type) (n : Nat) :
    behavioursOf .spec Reflection.targetHost (entry H n) = {Behaviour.traps} := Proofs.behaviours_eq H n

/-- Singleton actual public target observation set for EVERY admitted Core instantiation entry. -/
theorem instantiated_behaviours {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    behavioursOf .spec Reflection.targetHost c = {Behaviour.traps} := Proofs.instantiated_behaviours h

theorem instantiated_no_divergence {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    ¬ Diverges .spec Reflection.targetHost c := Proofs.instantiated_no_divergence h
end Silmaril.Wasm.V1.SOS.Instantiated
