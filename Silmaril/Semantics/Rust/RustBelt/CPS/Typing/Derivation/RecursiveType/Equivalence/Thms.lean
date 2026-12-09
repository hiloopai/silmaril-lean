module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Equivalence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveEquivalence

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- A syntactic witness derives the open premise of frozen `fixpoint_proper`. -/
theorem equiv_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : RecursiveBody} (same : Equiv L required a b)
    {x y : PackedType GF} (self : eqtype E L x y) :
    eqtype E L (a.interp x) (b.interp y) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.equiv_interp E L available same self

/-- Distinct guarded bodies can define contextually equivalent packed types. -/
theorem fixed_equiv (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : RecursiveBody} (guardA : a.Guarded) (guardB : b.Guarded)
    (same : Equiv L required a b) :
    eqtype E L (a.fixed (GF := GF) guardA) (b.fixed guardB) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.fixed_equiv E L available guardA guardB same

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
