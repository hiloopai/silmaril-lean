module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Defs

/-! # The sole lexical body of a lambda with structured parameters -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Reconstruction.Expression
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
    {ps : List String} (R : Resolver M ps.length)

theorem binding_exposes : Binding.Exposes (Form (ps := ps) R) := by
  intro q n qs tag
  cases tag with
  | input s h A => cases h <;> trivial
  | function s ts h A => cases h <;> first | trivial | exact ⟨rfl, fun i => by cases Fin.eq_zero i; rfl⟩

end Silmaril.Logic.Lem.Pattern.Source
