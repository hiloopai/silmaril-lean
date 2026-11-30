module

public import Silmaril.Computability.CappedSpace.TapeWindow.Defs
public import Silmaril.Computability.CappedSpace.Thms
import Silmaril.Proofs.Computability.CappedSpace.TapeWindow

public section

namespace Silmaril.Computability.CappedSpace.TapeWindow

open Silmaril.Semantics.Operational (StepsN)

variable {Q Γ : Type} {w : Window}

/-- Every eligible configuration, including a halt, has an injective code for
its control state, absolute head position and full vector of tape symbols. -/
theorem capBound (w : Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Fintype Q] [Fintype Γ] : (machine w m accept).CapBound 0 (count w Q Γ) :=
  Proofs.Computability.CappedSpace.TapeWindow.capBound w m accept

variable [Inhabited Γ]

theorem initial_represents [Inhabited Q] :
    Represents w (initial w : Config w Q Γ) BusyBeaver.Machine.initial :=
  Proofs.Computability.CappedSpace.TapeWindow.initial_represents

/-- Correspondence with the native step, including attempted overflow. -/
theorem step_agrees (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    {c : Config w Q Γ} {native : BusyBeaver.Config Q Γ} (repr : Represents w c native) :
    match m.step native with
    | none => (machine w m accept).step (some c) = none
    | some next =>
      if w.Contains next.head then
        ∃ target, (machine w m accept).step (some c) = some (some target) ∧ Represents w target next
      else (machine w m accept).step (some c) = some none :=
  Proofs.Computability.CappedSpace.TapeWindow.step_agrees m accept repr

/-- The same bound codes full native configurations with an in-window head
and blank cells outside, independently of reachability. -/
theorem nativeCode (w : Window) [Fintype Q] [Fintype Γ] :
    ∃ encode : {c : BusyBeaver.Config Q Γ // Eligible w c} → Fin (count w Q Γ), Function.Injective encode :=
  Proofs.Computability.CappedSpace.TapeWindow.nativeCode w

theorem eligible_of_path {m : BusyBeaver.Machine Q Γ} [Inhabited Q] {n : Nat}
    {final : BusyBeaver.Config Q Γ} (path : StepsN (WindowStep w m) n BusyBeaver.Machine.initial final) :
    Eligible w final :=
  Proofs.Computability.CappedSpace.TapeWindow.eligible_of_path path

/-- Exact acceptance for the native blank-tape machine, with every step
remaining in the fixed window. An undefined instruction halts without moving. -/
theorem decide_eq_true_iff (w : Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] :
    decide w m accept = true ↔
      ∃ n final, StepsN (WindowStep w m) n BusyBeaver.Machine.initial final ∧
        m.step final = none ∧ accept final.state = true :=
  Proofs.Computability.CappedSpace.TapeWindow.decide_eq_true_iff w m accept

/-- An attempted departure after any in-window blank-tape prefix rejects. -/
theorem decide_eq_false_of_overflow {m : BusyBeaver.Machine Q Γ} (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] {n : Nat} {last next : BusyBeaver.Config Q Γ}
    (path : StepsN (WindowStep w m) n BusyBeaver.Machine.initial last)
    (attempt : m.step last = some next) (outside : ¬ w.Contains next.head) : decide w m accept = false :=
  Proofs.Computability.CappedSpace.TapeWindow.decide_eq_false_of_overflow accept path attempt outside

end Silmaril.Computability.CappedSpace.TapeWindow
