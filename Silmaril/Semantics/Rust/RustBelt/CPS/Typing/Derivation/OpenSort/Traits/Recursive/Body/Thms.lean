module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Body.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortRecursiveTraits

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort} {n : Nat}

/-- Agreement of the ordinary type expression used by the trait checker
with the parametric body at the actual self binder. -/
theorem openRecursiveBody_interp (body : ParametricRecursiveBody (LftTerm Γ) n) (parameters : Types Γ n)
    (env : Env GF Γ) (self : TypeMeaning GF) :
    ((openRecursiveBody parameters body).interp (env.extend (s := .type) self)).ty =
      (recursiveBodyAt body parameters (env.extend (s := .type) self)).ty :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.interp_open_recursive_body body parameters env self


end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
