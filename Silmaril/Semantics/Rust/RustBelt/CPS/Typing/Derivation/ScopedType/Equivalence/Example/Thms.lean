module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Equivalence.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Equivalence.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample

open Iris Lifetime Packed

theorem bodiesDistinct : withUnit ≠ withoutUnit := by
  intro same
  cases same

theorem dataEquiv : RecursiveBody.Equiv [] [] withUnit withoutUnit :=
  .unique (.refl _) (.refl _) (.unitProduct .self)

/-- The reverse self assumption required by an invariant occurrence is
available to the equivalence rule. -/
theorem invariantSelfBoundary (κ : Lft) :
    RecursiveBody.Equiv [] [] (.unique κ .self) (.unique κ .self) ∧
      ¬ RecursiveBody.Subtype [] [] .positive (.unique κ .self) (.unique κ .self) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample.invariantSelfBoundary κ

theorem callableEquiv :
    ScopedType.Equiv [] [] ⟨[], []⟩ (#v[] : Vector Lft 0)
      (.function 1 withUnitInputs result) (.function 1 withoutUnitInputs result) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample.callableEquiv

variable {GF : BundledGFunctors} [TypeG GF]

theorem dataFixpointEquiv :
    eqtype [] [] (withUnit.fixed (GF := GF) withUnitGuard) (withoutUnit.fixed withoutUnitGuard) :=
  RecursiveBody.fixed_equiv [] [] (fun _ mem => mem) withUnitGuard withoutUnitGuard dataEquiv

theorem callableFixpointEquiv :
    eqtype [] [] (ScopedType.fixedFunction (GF := GF) (#v[] : Vector Lft 0) 1 withUnitInputs result [])
      (ScopedType.fixedFunction (#v[] : Vector Lft 0) 1 withoutUnitInputs result []) :=
  ScopedType.fixed_function_equiv [] [] (fun _ mem => mem) callableEquiv

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalenceExample
