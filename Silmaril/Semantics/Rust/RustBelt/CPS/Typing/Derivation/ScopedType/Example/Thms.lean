module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Example.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedRecursiveFunctionExample

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Select the outer and inner binders independently. The resulting
callback has an enclosing-lifetime argument and an inner-lifetime argument. -/
theorem inner_uses_both_scopes (outer : Lft) (self : PackedType GF) :
    inner.interp #v[outer] ⟨[], []⟩ self =
      packedFunction (fun localLfts : Vector Lft 1 =>
        let own := localLfts[0]
        ⟨fun call => [(own, outer), (call, outer), (call, own)],
          #v[sharedRef outer self, sharedRef own self], self⟩) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example.inner_uses_both_scopes outer self

/-- At the same inner selection, changing the enclosing lifetime changes
the interpreted callback's constraint list. -/
theorem outer_lifetime_changes_inner_environment {a b own call : Lft} (different : a ≠ b) :
    scopedFunctionExternal (#v[a] ++ #v[own]) ⟨[], []⟩ innerArgs (.data .self)
      [(.bound 1, .bound 0)] call ≠
    scopedFunctionExternal (#v[b] ++ #v[own]) ⟨[], []⟩ innerArgs (.data .self)
      [(.bound 1, .bound 0)] call :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example.outer_lifetime_changes_inner_environment different

theorem recursive_callable_shape :
    recursiveCallable (GF := GF) =
      packedFunction (fun outer : Vector Lft 1 =>
        ⟨fun _ => [], #v[inner.interp outer ⟨[], []⟩ recursiveCallable], recursiveCallable⟩) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example.recursive_callable_shape

theorem recursive_callable_width : (recursiveCallable (GF := GF)).size = 1 :=
  fixedFunction_width #v[] 1 outerArgs (.data .self) []

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType.Example
