module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-! Neel Krishnaswami's base assertion calculus, theory §5.3. Two possible
witnesses of an empty footprint. See NOTICES/KrishnaswamiSSA. -/

@[expose] public noncomputable section

namespace SSA.GhostWitnesses.Choice

open Ref SSA.Std

abbrev bit : sig.Ty := .sum .unit .unit
abbrev zero : Tm sig .pure [] bit := .inl .unit
abbrev family : Assn (model ℕ) [bit] := .emp
abbrev pre : Assn (model ℕ) [] := (family.subst zero).star .emp

abbrev post : LTyR (model ℕ) [] (.arr bit) := .arr bit .top Fx.one

/-- Return the witness or the constant left injection. -/
def tail (copy : Bool) : RTm (model ℕ) [bit] (.arr bit) .reg :=
  RTm.exit (if copy then .var .z else .inl .unit)

/-- The same region underneath observe or exhale. -/
def program (observe copy : Bool) : RTm (model ℕ) [] (.arr bit) .reg :=
  if observe then .observe bit family (tail copy) else .exhale bit family (tail copy)

end SSA.GhostWitnesses.Choice
