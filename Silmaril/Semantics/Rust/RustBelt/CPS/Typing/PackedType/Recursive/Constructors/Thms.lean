module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.RecursiveConstructors

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Lifetime Shared.UniqueRef Shared.OwnedPointer

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen owning-pointer guard, `own.v:125–126`. -/
theorem own_ptr_type_contractive (allocation : Nat) : TypeContractive (packedOwnPtr (GF := GF) allocation) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.own_ptr_type_contractive allocation

/-- Frozen unique-reference guard, `uniq_bor.v:75–76`. -/
theorem uniq_ref_type_contractive (κ : Lft) : TypeContractive (packedUniqueRef (GF := GF) κ) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.uniq_ref_type_contractive κ

/-- Ordered products preserve the frozen mixed step index. -/
theorem product_type_dist {n : Nat} {a b : List (PackedType GF)}
    (h : List.Forall₂ (typeDist2 n) a b) : typeDist2 n (packedProduct a) (packedProduct b) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.product_type_dist h

/-- Ordered sums preserve the index with the same selected tag and padding. -/
theorem sum_type_dist {n : Nat} {a b : List (PackedType GF)}
    (h : List.Forall₂ (typeDist2 n) a b) : typeDist2 n (packedSum a) (packedSum b) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sum_type_dist h

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
