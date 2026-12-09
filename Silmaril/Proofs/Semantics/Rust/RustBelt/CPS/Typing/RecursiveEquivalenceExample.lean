module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample

open Silmaril.Semantics.Rust.RustBelt
open CPS.Typing CPS.Typing.RecursiveEquivalenceExample
open Iris Lifetime Packed

theorem invariantSelfBoundary (κ : Lft) :
    RecursiveBody.Equiv [] [] (.unique κ .self) (.unique κ .self) ∧
      ¬ RecursiveBody.Subtype [] [] .positive (.unique κ .self) (.unique κ .self) := by
  refine ⟨.unique (.refl _) (.refl _) .self, ?_⟩
  intro sub
  cases sub with
  | unique _ _ reverse => exact nomatch reverse

theorem callableEquiv :
    ScopedType.Equiv [] [] ⟨[], []⟩ (#v[] : Vector Lft 0)
      (.function 1 withUnitInputs result) (.function 1 withoutUnitInputs result) := by
  refine .function (fun _ _ => rfl) ?_ ?_
  · intro selected
    refine .push .nil (.function (fun _ _ => rfl) ?_ ?_)
    · exact fun _ => .push .nil (.data .self)
    · exact fun _ => .data (.unique (.refl _) (.refl _) (.symm (.unitProduct .self)))
  · exact fun _ => .data (.unique (.refl _) (.refl _) .self)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample
