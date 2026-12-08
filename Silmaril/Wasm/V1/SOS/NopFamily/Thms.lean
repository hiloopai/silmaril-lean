module

public import Silmaril.Wasm.V1.SOS.NopFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NopFamily

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NopFamily
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

theorem StepsN.erase {H : Type} {host : HostSemantics H} {n : Nat} {a b : Config H}
    (h : StepsN host n a b) : Steps host a b := Proofs.erase h

theorem StepsN.trans {H : Type} {host : HostSemantics H} {n m : Nat} {a b c : Config H}
    (h : StepsN host n a b) (g : StepsN host m b c) : StepsN host (n + m) a c := Proofs.trans h g

theorem StepsN.map {H : Type} {host : HostSemantics H} {n : Nat} {a b : Config H}
    (h : StepsN host n a b) (F : Config H → Config H)
    (hf : ∀ {x y}, Step host x y → Step host (F x) (F y)) : StepsN host n (F a) (F b) :=
  Proofs.map h F hf

/-- Compositional nop removal in front of any administrative tail. -/
theorem nops {H : Type} (host : HostSemantics H) (s : Store H) (f : Frame)
    (tail : List Admin) (n : Nat) :
    StepsN host n ⟨s, f, expression (List.replicate n .nop) ++ tail⟩ ⟨s, f, tail⟩ :=
  Proofs.nops host s f tail n

theorem valid (n : Nat) : Validation.ModuleValid (sourceModule n) := Proofs.valid n

/-- Actual native allocation, closure, fresh address and initial invocation. -/
theorem prepare_exact {H : Type} (s : Store H) (n : Nat) :
    prepare? s (sourceModule n) [] = some (prepared s n) := Proofs.prepare_exact s n

theorem advance_step {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    {p q : Phase} (h : advance n p = some q) : Step host (config s n p) (config s n q) :=
  Proofs.advance_step host s n h

/-- Native witness of exactly n+3 reductions; not a lower bound on every native path. -/
theorem trace {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    StepsN host (n + 3) (NoStart.initial (prepared s n)) (config s n .done) :=
  Proofs.trace host s n

/-- Every bounded staged residual has a native finite trace. -/
theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (n fuel : Nat)
    (p : Phase) : Steps host (config s n p) (config s n (run n fuel p).1) :=
  Proofs.run_sound host s n fuel p

/-- Exact remaining nop count after invocation and a bounded body prefix. -/
theorem run_prefix (n used : Nat) (hu : used ≤ n) :
    run n (used + 1) .invoke = (.body (n - used), .fuelLimit) := Proofs.run_prefix n used hu

theorem run_limit (n : Nat) : run n (n + 3) .invoke = (.done, .fuelLimit) := Proofs.run_limit n

/-- One additional observation, not one additional native transition. -/
theorem run_return (n extra : Nat) : run n (n + 4 + extra) .invoke = (.done, .returned) :=
  Proofs.run_return n extra

theorem instantiated {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    Instantiation host s (sourceModule n) [] (prepared s n).store (prepared s n).module
      (.values []) := Proofs.instantiated host s n
end Silmaril.Wasm.V1.SOS.NopFamily
