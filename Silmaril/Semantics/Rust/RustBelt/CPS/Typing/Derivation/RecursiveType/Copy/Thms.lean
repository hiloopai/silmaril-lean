module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveTypeCopy

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Packed Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- Interpret an open Copy derivation at any packed Copy substitution. -/
theorem interp_copy {body : RecursiveBody} (copy : body.Copyable)
    (self : PackedType GF) (selfCopy : PackedCopy self) : PackedCopy (body.interp self) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.interp_copy copy self selfCopy

/-- Recursive Copy from the [appendix's Copy judgment](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=8).
Both guardedness and the Copy premise for the open body are syntactic. -/
theorem fixed_copy {body : RecursiveBody} (guard : body.Guarded) (copy : body.Copyable) :
    PackedCopy (body.fixed (GF := GF) guard) :=
  fixpoint_copy _ (interp_contractive guard) (interp_copy copy)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
