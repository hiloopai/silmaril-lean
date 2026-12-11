module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Loop
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Boundary

/-! # Recursive outcomes and boundaries of the observational equivalence -/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples

open Institution

/-- Both an immediate return and arbitrarily long runs with a changed
register are possible in one model from one input. -/
theorem immediate :
    returns (positionalOp (I := port) Counter (normalize admitted).val clockModel initial)
      ⟨0⟩ (0, .inl .unit) ⟨1⟩ :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.immediate

theorem overwritten (k : Nat) :
    returns (positionalOp (I := port) Counter (normalize admitted).val clockModel initial)
      ⟨0⟩ (0, .inr .unit) ⟨k + 2⟩ :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.overwritten k

example (k : Nat) : returns (rtlOp Counter admitted clockModel initial) ⟨0⟩ (0, .inr .unit) ⟨k + 2⟩ := by
  rw [normalize_op]
  exact overwritten k

example (k : Nat) :
    returns (denoteAt clockModel.instructions (normalize admitted).val.typed.erase initial)
      ⟨0⟩ (0, .inr .unit) ⟨k + 2⟩ := by
  have h := overwritten k
  rw [positionalOp_eq] at h
  exact h

theorem no_exit (M : Model (May Counter) sig) (ρ : Input port) :
    positionalOp (I := port) Counter (normalize spinning).val M ρ = stuck :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.no_exit M ρ

theorem poll_blocked (ρ : Input port) :
    positionalOp (I := port) Counter (normalize admitted).val blocked ρ = stuck :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.poll_blocked ρ

/-- The may model with no primitive transitions equates a blocked call with
a silent self-loop at every input. -/
theorem blocked_eq_spin :
    arrow blocked.instructions (normalize admitted).val.typed.erase =
      arrow blocked.instructions (normalize spinning).val.typed.erase := by
  apply (satisfies_iff (mayFailure Counter) blocked admitted spinning).mpr
  intro ρ
  rw [rtlDen_eq, rtlDen_eq, ← rtlOp_eq, ← rtlOp_eq, normalize_op, normalize_op, poll_blocked, no_exit]

/-- The same equation fails in the clock model. -/
theorem clock_distinguishes :
    arrow clockModel.instructions (normalize admitted).val.typed.erase ≠
      arrow clockModel.instructions (normalize spinning).val.typed.erase := fun h => by
  have eq := (satisfies_iff (mayFailure Counter) clockModel admitted spinning).mp h initial
  rw [rtlDen_eq, rtlDen_eq, ← rtlOp_eq, ← rtlOp_eq, normalize_op, normalize_op, no_exit] at eq
  exact (eq ▸ immediate : returns (stuck : May Counter (Result Sorts)) ⟨0⟩ (0, .inl .unit) ⟨1⟩)

-- Check the inverse sentence map on two distinct behavior classes.
example :
    ((denotationIso port (mayFailure Counter) Eq).inv.app sig).sen
      (positionalClass (mayFailure Counter) (normalize admitted),
       positionalClass (mayFailure Counter) (normalize spinning)) =
      (rtlClass (mayFailure Counter) admitted, rtlClass (mayFailure Counter) spinning) :=
  denotationIso_inv_apply (mayFailure Counter) Eq admitted spinning

/-- First-match lookup cannot select the second occurrence of an exit,
even after taking the observational quotient. -/
theorem outside_image :
    positionalDen (I := repeated) second ∉ (positionalLanguage repeated (mayFailure Counter)).programs sig :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.outside_image

-- An unreachable abort still prevents admission of the whole written table.
example : (compile { spin with blocks := spin.blocks ++
      [(⟨true⟩, ⟨⟨true⟩, .let1 ⟨false⟩ (.abort .unit) (.term (.br ⟨false⟩ .unit))⟩)] }
    port.exits port.names).isNone = true := by decide

end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples
