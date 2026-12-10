module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples.Defs

/-! # A positional behavior outside the image -/

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat Silmaril.Isotope.Bridge.NamedFlat.Normalization
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
open Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples

private theorem avoids_second (p : Name × Value (Atoms Sorts)) :
    (treeExitNumber repeated.exits p).1 ≠ 1 := by
  obtain ⟨⟨b⟩, _⟩ := p
  cases b
  · exact (by decide : 2 ≠ 1)
  · exact (by decide : 0 ≠ 1)

private theorem selects_second :
    returns (positionalOp (I := repeated) Counter second clockModel initial)
      ⟨0⟩ (1, .inl .unit) ⟨0⟩ :=
  LambdaSSA.Semantics.Region.Eval.cfg (.br .var) (.exit (by decide))

theorem outside_image :
    positionalDen (I := repeated) second ∉ (positionalLanguage repeated (mayFailure Counter)).programs sig := by
  rw [← transfer_eq]
  rintro ⟨a, eq⟩
  rw [← rtlOp_eq, ← positionalOp_eq] at eq
  have hit := selects_second
  rw [← eq] at hit
  obtain ⟨out, _, slot⟩ := hit
  exact avoids_second (Silmaril.SSA.LambdaRTL.obs out) (congrArg Prod.fst slot)

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Examples
