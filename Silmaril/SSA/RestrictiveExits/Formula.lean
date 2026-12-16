module

public import Silmaril.SSA.RestrictiveExits.Witness

/-! # Inhabited closed formulas with no equivariant selection from value contexts -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity

abbrev Distinct := {p : ℕ × ℕ // p.1 ≠ p.2}

scoped instance : Nominal ℕ Distinct where
  smul π x := ⟨π • x.val, π.toPerm.injective.ne x.property⟩
  one_smul x := Subtype.ext (one_smul (FinPerm ℕ) x.val)
  mul_smul π σ x := Subtype.ext (mul_smul π σ x.val)
  exists_supports x := ⟨supp x.val, fun π h => Subtype.ext (supp_supports x.val π h)⟩

/-- For the inner flag, even a closed formula denoting the empty part is available. -/
abbrev inner := threads PUnit

/-- The formula type is inhabited. Each formula carries two distinct names.
Its semantics and level are constant, just as for the inner example. -/
abbrev outer := threads Distinct

end Silmaril.SSA.RestrictiveExits.Witness
