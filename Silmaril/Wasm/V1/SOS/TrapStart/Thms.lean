module

public import Silmaril.Wasm.V1.SOS.TrapStart.Defs
import Silmaril.Proofs.Wasm.V1.SOS.TrapStart

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.TrapStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open NopFamily (StepsN)

theorem valid (n : Nat) : Validation.ModuleValid (sourceModule n) := Proofs.valid n

theorem prepare_exact {H : Type} (s : Store H) (n : Nat) :
    prepare? s (sourceModule n) [] = some (prepared s n) := Proofs.prepare_exact s n

/-- Reusable native singleton-unreachable inversion. -/
theorem unreachable_successor {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) (hc : c.code = [.source .unreachable]) :
    d = ⟨c.store, c.frame, [.trap]⟩ := Proofs.unreachable h hc

theorem advance_step {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    {p q : Phase} (h : advance n p = some q) : Step host (config s n p) (config s n q) :=
  Proofs.advance_step host s n h

theorem trace {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) :
    StepsN host (n + 4) (NoStart.initial (prepared s n)) (config s n .done) := Proofs.trace host s n

/-- Every native derivation, including redundant contexts, has the staged successor. -/
theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) (d : Config H) : Step host (config s n p) d ↔
      ∃ q, advance n p = some q ∧ d = config s n q := Proofs.step_iff host s n p d

theorem terminal_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    FamilyInversion.Terminal host (config s n p) ↔ p = .done := Proofs.terminal_iff host s n p

/-- Every finite maximal native path has exactly n+4 reductions and singleton-trap residual. -/
theorem maximal_length {H : Type} {host : HostSemantics H} {s : Store H} {n k : Nat}
    {d : Config H} (h : StepsN host k (NoStart.initial (prepared s n)) d)
    (ht : FamilyInversion.Terminal host d) : k = n + 4 ∧ d = config s n .done :=
  Proofs.maximal_length h ht

/-- Native trap result preserves exact prepared store and outer module frame. -/
theorem terminal_result {H : Type} {host : HostSemantics H} {s after : Store H}
    {n : Nat} {f : Frame} {r : Result}
    (h : Steps host (NoStart.initial (prepared s n)) ⟨after, f, result r⟩) :
    after = (prepared s n).store ∧ f = outer s ∧ r = .trap := Proofs.terminal_result h

theorem no_divergence {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) : ¬ Diverges host (config s n p) := Proofs.no_divergence host s n p

theorem no_stutter {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    ¬ Step host (config s n p) (config s n p) := Proofs.no_stutter host s n p

/-- Existing native Instantiation expresses trapped start directly; no shared relation edit. -/
theorem instantiation_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (after : Store H) (module : ModuleInst) (r : Result) :
    Instantiation host s (sourceModule n) [] after module r ↔
      after = (prepared s n).store ∧ module = (prepared s n).module ∧ r = .trap :=
  Proofs.instantiation_iff host s n after module r

theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (n fuel : Nat)
    (p : Phase) : Steps host (config s n p) (config s n (run n fuel p).1) :=
  Proofs.run_sound host s n fuel p

theorem run_limit (n : Nat) : run n (n + 4) .invoke = (.done, .fuelLimit) := Proofs.run_limit n

/-- One further observation reports trapped; not an additional native reduction. -/
theorem run_trap (n extra : Nat) : run n (n + 5 + extra) .invoke = (.done, .trapped) :=
  Proofs.run_trap n extra
end Silmaril.Wasm.V1.SOS.TrapStart
