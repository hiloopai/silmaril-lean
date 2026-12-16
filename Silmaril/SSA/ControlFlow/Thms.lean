module

public import Silmaril.SSA.ControlFlow.Defs
public import Silmaril.Semantics.Region.Semantic.Thms
import Silmaril.Proofs.SSA.ControlFlow.Driver

public section
namespace Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region

/-- Missing addresses, ambiguous bindings and malformed argument packets
have no accepted successor. This does not assert that the machine traps. -/
theorem dispatch_iff {P L S : Type*} [DecidableEq P] {Args : L → Type*}
    (bindings : List (P × L)) (read : (l : L) → S → Option (Args l))
    (target : Option P) (store : S) (j : Jump Args) :
    dispatch? bindings read target store = some j ↔
      ∃ pc, target = some pc ∧ destinations bindings pc = [j.1] ∧ read j.1 store = some j.2 :=
  Proofs.SSA.ControlFlow.Driver.dispatch_iff bindings read target store j

/-- Accessibility and progress force at least one finite boundary
observation from an internal state, even under nondeterminism. -/
theorem terminal_of_finishes {S L E H : Type*} {T : TransitionSystem S L E H} {U : L → Prop}
    {s : S} (fin : Finishes T U s) (here : U (T.pc s)) :
    (∃ es t, FirstExit T U s es t) ∨ (∃ es t k, Inside T U s es t ∧ T.halt t k) :=
  Proofs.SSA.ControlFlow.Driver.terminal_of_finishes fin here

/-- In a deterministic system one actual exit gives accessibility,
progress, a unique trace and final state, and exclusion of every halt. -/
theorem determines_exit {S L E H : Type*} {T : TransitionSystem S L E H} {U : L → Prop}
    (det : DeterministicSteps T) {s es t} (path : FirstExit T U s es t) :
    Finishes T U s ∧ (∀ fs u, FirstExit T U s fs u → fs = es ∧ u = t) ∧
      (∀ fs u k, Inside T U s fs u → ¬ T.halt u k) :=
  Proofs.SSA.ControlFlow.Driver.determines_exit det path

namespace Driver

variable {A B L X : Type*} {d : Driver A B L X}

theorem deterministic (d : Driver A B L X) : DeterministicSteps d.system :=
  Proofs.SSA.ControlFlow.Driver.deterministic d

/-- A larger budget cannot change a result already observed. -/
theorem run_unique {n m : Nat} {a : A} {b c : B}
    (left : d.run n a = some b) (right : d.run m a = some c) : b = c :=
  Proofs.SSA.ControlFlow.Driver.run_unique left right

/-- Exact finite behavior, including the trace and final packet. -/
theorem exit_iff (d : Driver A B L X) (a : A) (es : List Empty) (t : A ⊕ B) :
    FirstExit d.system internal (.inl a) es t ↔
      ∃ b n, t = .inr b ∧ es = [] ∧ d.run n a = some b :=
  Proofs.SSA.ControlFlow.Driver.exit_iff d a es t

/-- Determinism and the absence of halts make one finite return
sufficient for accessibility and progress on all internal paths. -/
theorem finishes_iff (d : Driver A B L X) (a : A) :
    Finishes d.system internal (.inl a) ↔ ∃ n b, d.run n a = some b :=
  Proofs.SSA.ControlFlow.Driver.finishes_iff d a

/-- Without progress, failure at every budget can also mean stuckness. -/
theorem diverges_iff (d : Driver A B L X) (progress : ∀ a, (d.next a).isSome) (a : A) :
    Diverges d.system internal (.inl a) ↔ ∀ n, d.run n a = none :=
  Proofs.SSA.ControlFlow.Driver.diverges_iff d progress a

/-- A representation change that commutes with each deterministic
step preserves every budget, even at back edges and failed operations. -/
theorem run_map {C D K Y : Type*} (src : Driver A B L X) (dst : Driver C D K Y)
    (live : A → C) (out : B → D)
    (forward : ∀ a, dst.next (live a) = (src.next a).map (Sum.map live out))
    (n : Nat) (a : A) : dst.run n (live a) = (src.run n a).map out :=
  Proofs.SSA.ControlFlow.Driver.run_map src dst live out forward n a

end Driver
end Silmaril.SSA.ControlFlow
