module

public import Silmaril.Wasm.V1.SOS.FamilyInversion.Defs
import Silmaril.Proofs.Wasm.V1.SOS.FamilyInversion

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.FamilyInversion
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.SOS.NopFamily

/-- Reusable native inversion: a leading nop is removed, not skipped or stuttered. -/
theorem nop_prefix {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) {tail : List Admin} (hc : c.code = .source .nop :: tail) :
    d = ⟨c.store, c.frame, tail⟩ := Proofs.nop_prefix h hc

/-- Reusable exact native successor under an actual frame and label, for any tail. -/
theorem framed_nop_prefix {H : Type} {host : HostSemantics H} {s : Store H}
    {outer inner : Frame} {n l : Nat} {cont : Expr} {tail : List Admin} {d : Config H}
    (h : Step host ⟨s, outer, [.frame n inner [.label l cont (.source .nop :: tail)]]⟩ d) :
    d = ⟨s, outer, [.frame n inner [.label l cont tail]]⟩ := Proofs.framed_body h

/-- Exact correspondence with every native step at the actual family phases. -/
theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) (d : Config H) : Step host (config s n p) d ↔
      ∃ q, advance n p = some q ∧ d = config s n q := Proofs.step_iff host s n p d

theorem no_stutter {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    ¬ Step host (config s n p) (config s n p) := Proofs.no_stutter host s n p

theorem terminal_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat) (p : Phase) :
    Terminal host (config s n p) ↔ p = .done := Proofs.terminal_iff host s n p

/-- Every native counted prefix conserves reductions plus remaining rank. -/
theorem counted {H : Type} {host : HostSemantics H} {s : Store H} {n k : Nat}
    {a b : Config H} (h : StepsN host k a b) (p : Phase) (ha : a = config s n p) :
    ∃ q, b = config s n q ∧ k + rank n q = rank n p := Proofs.counted h p ha

/-- Every finite maximal native execution has exactly n+3 reductions and exact final state. -/
theorem maximal_length {H : Type} {host : HostSemantics H} {s : Store H} {n k : Nat}
    {d : Config H} (h : StepsN host k (NoStart.initial (prepared s n)) d)
    (ht : Terminal host d) : k = n + 3 ∧ d = config s n .done := Proofs.maximal_length h ht

theorem reachable {H : Type} {host : HostSemantics H} {s : Store H} {n : Nat}
    {d : Config H} (h : Steps host (NoStart.initial (prepared s n)) d) :
    ∃ q, d = config s n q := Proofs.reachable h

/-- Exact native result, excluding trap and any changed store/frame. -/
theorem terminal_result {H : Type} {host : HostSemantics H} {s after : Store H}
    {n : Nat} {f : Frame} {r : Result}
    (h : Steps host (NoStart.initial (prepared s n)) ⟨after, f, result r⟩) :
    after = (prepared s n).store ∧ f = outer s ∧ r = .values [] := Proofs.terminal_result h

/-- Well-founded native reduction rank excludes actual infinite traces, independently of fuel. -/
theorem no_divergence {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (p : Phase) : ¬ Diverges host (config s n p) := Proofs.no_divergence host s n p

theorem instantiation_iff {H : Type} (host : HostSemantics H) (s : Store H) (n : Nat)
    (after : Store H) (module : ModuleInst) (r : Result) :
    Instantiation host s (sourceModule n) [] after module r ↔
      after = (prepared s n).store ∧ module = (prepared s n).module ∧ r = .values [] :=
  Proofs.instantiation_iff host s n after module r
end Silmaril.Wasm.V1.SOS.FamilyInversion
