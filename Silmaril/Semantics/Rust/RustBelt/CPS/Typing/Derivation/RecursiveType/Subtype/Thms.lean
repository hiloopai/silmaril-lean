module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveSubtype

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Iris Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Interpret the open bodies at related packed substitutions, reversing
the substitutions where the syntax reverses polarity. -/
theorem subtype_interp (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {p : Polarity} {a b : RecursiveBody}
    (sub : Subtype L required p a b) {x y : PackedType GF} (self : subtype E L x y) :
    subtype E L (a.interp (p.left x y)) (b.interp (p.right x y)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.subtype_interp E L available sub self

/-- Published [T-rec](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=10)
via frozen [`fixpoint_mono`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L100-115).
Both open bodies have independent syntactic guards. -/
theorem fixed_subtype (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {a b : RecursiveBody} (guardA : a.Guarded) (guardB : b.Guarded)
    (sub : Subtype L required .positive a b) :
    subtype E L (a.fixed (GF := GF) guardA) (b.fixed guardB) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.fixed_subtype E L available guardA guardB sub

/-- Equal substitution widths give equal body widths, including
the packed sum maximum and the product's ordered field widths. -/
theorem subtype_width {L : LocalCtx} {E : ExternalCtx} {p : Polarity} {a b : RecursiveBody}
    (sub : Subtype L E p a b) (w : Nat) : a.width w = b.width w :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody.subtype_width sub w

theorem fixed_subtype_width {L : LocalCtx} {E : ExternalCtx} {a b : RecursiveBody}
    (guardA : a.Guarded) (guardB : b.Guarded) (sub : Subtype L E .positive a b) :
    (a.fixed (GF := GF) guardA).size = (b.fixed (GF := GF) guardB).size := by
  rw [fixed_width, fixed_width]
  exact subtype_width sub 1

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
