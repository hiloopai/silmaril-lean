module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort} {n : Nat}

/-- A syntax-only body trait judgment with separate ambient and self hypotheses. -/
abbrev RecursiveBodyHasTrait (ambient : TraitContext Γ) (selfTraits : List Trait) (trait : Trait)
    (body : ParametricRecursiveBody (LftTerm Γ) n) (parameters : Types Γ n) : Prop :=
  HasTrait (ambient.withSelf selfTraits) trait (openRecursiveBody parameters body)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
