module

public import Silmaril.Wasm.V1.SOS.Termination.Defs
import Silmaril.Proofs.Wasm.V1.SOS.TerminationRank

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Termination
open Silmaril.Wasm.Execution.Core

/-- Local context inversion reusable by the complementary successful family. -/
theorem frame_label_inv {H : Type} {s : Store H} {f : Frame} {body : List Admin} {d : Config H}
    (h : Step .spec Reflection.targetHost ⟨s, f, [.frame 0 f [.label 0 [] body]]⟩ d) :
    ∃ s' f' code, Step .spec Reflection.targetHost ⟨s, f, [.label 0 [] body]⟩ ⟨s', f', code⟩ ∧
      d = ⟨s', f, [.frame 0 f' code]⟩ := Proofs.frame_label_inv h

/-- Exhaustive nop-prefix inversion, independent of the residual continuation. -/
theorem framed_nop {H : Type} {s : Store H} {f : Frame} {tail : List Admin} {d : Config H}
    (h : Step .spec Reflection.targetHost
      ⟨s, f, [.frame 0 f [.label 0 [] (.plain .nop :: tail)]]⟩ d) :
    d = ⟨s, f, [.frame 0 f [.label 0 [] tail]]⟩ := Proofs.framed_nop h

/-- Actual typed call_ref enters the allocated Wasm closure, including its frame and label. -/
theorem invoke_successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .invoke) d) : d = config H n (.body n) :=
  Proofs.invoke_successor h

theorem body_zero {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n (.body 0)) d) : d = config H n .labelTrap :=
  Proofs.body_zero h

theorem body_succ {H : Type} {n k : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n (.body (k+1))) d) : d = config H n (.body k) :=
  Proofs.body_succ h

theorem label_trap {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .labelTrap) d) : d = config H n .frameTrap :=
  Proofs.label_trap h

theorem frame_trap {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .frameTrap) d) : d = config H n .done :=
  Proofs.frame_trap h

/-- Every actual Core Step decreases rank, with no assumed source simulation or chosen path. -/
theorem descent {H : Type} {n : Nat} {p : Phase} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n p) d) :
    ∃ q, d = config H n q ∧ rank n q < rank n p := Proofs.descent h

/-- The finite phase invariant covers every configuration reachable by actual Core Steps. -/
theorem reachable {H : Type} {n : Nat} {c : Config H}
    (h : Steps .spec Reflection.targetHost (Reflection.entry H n) c) :
    ∃ p, c = config H n p ∧ rank n p ≤ n + 4 := Proofs.reachable h

/-- Well-founded exclusion of actual infinite Core traces, for every residual. -/
theorem no_divergence (H : Type) (n : Nat) (p : Phase) :
    ¬ Diverges .spec Reflection.targetHost (config H n p) := Proofs.no_divergence H n p

theorem entry_no_divergence (H : Type) (n : Nat) :
    ¬ Diverges .spec Reflection.targetHost (Reflection.entry H n) := no_divergence H n .invoke

/-- Unrestricted observation-label iff at the actual public Core behavioursOf boundary. -/
theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec Reflection.targetHost (Reflection.entry H n) ↔ b = .traps :=
  Proofs.behaviour_iff H n b

/-- Actual target denotation equality, not only a finite trap witness or finite uniqueness. -/
theorem behaviours_eq (H : Type) (n : Nat) :
    behavioursOf .spec Reflection.targetHost (Reflection.entry H n) = {Behaviour.traps} :=
  Proofs.behaviours_eq H n
end Silmaril.Wasm.V1.SOS.Termination
