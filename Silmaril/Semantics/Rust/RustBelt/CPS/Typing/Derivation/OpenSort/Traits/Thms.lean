module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortTraits

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort}

theorem TraitContext.withSelf_satisfied {ambient : TraitContext Γ} {selfTraits : List Trait}
    {env : Env GF Γ} {self : TypeMeaning GF}
    (available : ambient.Satisfied env) (selfAvailable : ∀ trait ∈ selfTraits, trait.holds self.ty) :
    (ambient.withSelf selfTraits).Satisfied (env.extend (s := .type) self) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.trait_context_with_self available selfAvailable

/-- Soundness over any valuation of the mixed sorts which satisfies
the explicitly declared type-variable trait hypotheses. -/
theorem HasTrait.sound {assumptions : TraitContext Γ} {trait : Trait} {ty : Ty Γ}
    (checked : HasTrait assumptions trait ty) (env : Env GF Γ)
    (available : assumptions.Satisfied env) : trait.holds (ty.interp env).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.has_trait_sound checked env available

theorem HasTrait.sound_unconditional {trait : Trait} {ty : Ty Γ}
    (checked : HasTrait [] trait ty) (env : Env GF Γ) : trait.holds (ty.interp env).ty :=
  checked.sound env (fun _ _ member => nomatch member)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
