module

public import Silmaril.Wasm.V1.SOS.Reflection.Defs
import Silmaril.Proofs.Wasm.V1.SOS.Reflection

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Reflection
open Silmaril.Wasm.Execution.Core

/-- Proved for the code and stored closure of the actual mapped prepared family. -/
theorem free (H : Type) (n : Nat) : Cfg.ProfileFree.ConfigFree (entry H n) := Proofs.free H n

theorem trap_run (H : Type) (n : Nat) :
    ∃ d, Entry.Finishes .spec targetHost (entry H n) d .trap := Proofs.trap_run H n

/-- Target-side result uniqueness, not raw primitive-step uniqueness. -/
theorem finishes_unique {H : Type} {n : Nat} {a b : Config H} {r q : Result}
    (ha : Entry.Finishes .spec targetHost (entry H n) a r)
    (hb : Entry.Finishes .spec targetHost (entry H n) b q) : a = b ∧ r = q := Proofs.finishes_unique ha hb

/-- Every actual finite Core result is trap, including exclusion of values and exceptions. -/
theorem result_iff (H : Type) (n : Nat) (r : Result) :
    (∃ d, Entry.Finishes .spec targetHost (entry H n) d r) ↔ r = .trap := Proofs.result_iff H n r

theorem finite_observation_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    (∃ d r, Entry.Finishes .spec targetHost (entry H n) d r ∧ b = r.toBehaviour) ↔ b = .traps :=
  Proofs.finite_observation_iff H n b

/-- Exact existing named observation iff on the non-divergence observation domain. -/
theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) (hb : b ≠ .diverges) :
    b ∈ behavioursOf .spec targetHost (entry H n) ↔ b = .traps := Proofs.behaviour_iff H n b hb

/-- Exhaustive observation upper bound; this deliberately leaves divergence undecided. -/
theorem behaviour_cases (H : Type) (n : Nat) {b : Behaviour Val}
    (hb : b ∈ behavioursOf .spec targetHost (entry H n)) : b = .traps ∨ b = .diverges :=
  Proofs.behaviour_cases H n hb

/-- Reflection of finite target results to the real native prepared Instantiation. -/
theorem native_result_iff (H : Type) (n : Nat) (r : Silmaril.Wasm.Execution.Runtime.Result) :
    (∃ d, Entry.Finishes .spec targetHost (entry H n) d r.toCore) ↔
      V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls ({} : V1.Execution.Store H)
        (TrapStart.sourceModule n) [] (TrapStart.prepared ({} : V1.Execution.Store H) n).store
        (TrapStart.prepared ({} : V1.Execution.Store H) n).module r := Proofs.native_result_iff H n r
end Silmaril.Wasm.V1.SOS.Reflection
