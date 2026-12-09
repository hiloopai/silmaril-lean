module

public import Silmaril.Cerberus.Bmc.SCClock.Thms

namespace Silmaril.Tests.Cerberus.BmcSCClock

open Silmaril.Cerberus.Bmc.SCClock
open Silmaril.Cerberus.Bmc.ConcreteRC11

private def event (a : Fin 5) : Event :=
  match a.val with
  | 0 => ⟨.initial, .store .seqCst⟩
  | 1 => ⟨.ordinary 0, .fence .seqCst⟩
  | 2 => ⟨.ordinary 0, .rmw .seqCst⟩
  | 3 => ⟨.ordinary 0, .load .acquire⟩
  | _ => ⟨.ordinary 0, .store .seqCst⟩

private def active (a : Fin 5) : Bool := a != 2
private def keep (a : Fin 5) : Bool := a == 0
private def prior (a : Fin 5) : Int := if a == 3 then 80 else -7

-- The active fence and store get fresh distinct clocks. Initial SC is not
-- excluded, the negative pin survives, and ties off the active SC set are fine.
example : (List.ofFn (complete event active keep prior)) = [-7, 82, -7, 80, 85] := by decide
example : (List.ofFn (eligible event active)) = [true, true, false, false, true] := by decide

-- Conflicting pins on an active initial store and an active fence cannot be repaired.
example : ¬ ∃ c, Valid event active c ∧
    ∀ a, eligible event active a = false ∨ (keep a || a == 1) = true → c a = prior a := by
  rw [exists_iff]
  intro h
  exact h 0 1 (by decide) (by decide) (by decide) (by decide)

end Silmaril.Tests.Cerberus.BmcSCClock
