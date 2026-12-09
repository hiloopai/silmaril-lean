module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Uninit.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Uninit

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.BI Iris.Std
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem packed_uninit_size (width : Nat) : (packedUninit (GF := GF) width).size = width :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.packed_uninit_size width

/-- The concrete length ownership used by allocation agrees with the
packed cell-product interpretation on the exact same vector. -/
theorem packed_uninit_own (width : Nat) (tid : NaInvPoolName) (vs : List Value) :
    (packedUninit (GF := GF) width).own tid vs ⊣⊢ uninitOwnership width tid vs :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.packed_uninit_own width tid vs

/-- Frozen `uninit_wf`. The type mentions no lifetimes and requires no external edges. -/
def packed_uninit_wf (width : Nat) : TyWf (packedUninit (GF := GF) width) :=
  ⟨[], []⟩

/-- Split and recombine the very same cells at the left width, preserving
the original points-to fraction on every cell. -/
theorem uninit_cells_split (m n : Nat) (tid : NaInvPoolName) (q : Qp) (l : Location) :
    copyCellsAt (uninitOwnership (m + n) (GF := GF)) l q tid ⊣⊢
      copyCellsAt (uninitOwnership m) l q tid ∗ copyCellsAt (uninitOwnership n) (l.shift m) q tid :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.uninit_cells_split m n tid q l

/-- Partition the uninitialized width into adjacent fields using the
same cell-product ownership and sharing. -/
theorem uninit_product2_eqtype (E : ExternalCtx) (L : LocalCtx) (m n : Nat) :
    eqtype E L (packedUninit (GF := GF) (m + n)) (packedProduct2 (packedUninit m) (packedUninit n)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.uninit_product2_eqtype E L m n

/-- Frozen [`uninit_product_subtype_cons_r`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L80-89). -/
theorem uninit_product_subtype_cons_r (E : ExternalCtx) (L : LocalCtx)
    (width : Nat) (head : PackedType GF) (rest : List (PackedType GF))
    (fits : head.size ≤ width)
    (first : subtype E L (packedUninit head.size) head)
    (remaining : subtype E L (packedUninit (width - head.size)) (packedProduct rest)) :
    subtype E L (packedUninit width) (packedProduct (head :: rest)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.uninit_product_subtype_cons_r E L width head rest fits first remaining

/-- Frozen [`uninit_product_subtype_cons_l`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L90-99). -/
theorem uninit_product_subtype_cons_l (E : ExternalCtx) (L : LocalCtx)
    (width : Nat) (head : PackedType GF) (rest : List (PackedType GF))
    (fits : head.size ≤ width)
    (first : subtype E L head (packedUninit head.size))
    (remaining : subtype E L (packedProduct rest) (packedUninit (width - head.size))) :
    subtype E L (packedProduct (head :: rest)) (packedUninit width) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.uninit_product_subtype_cons_l E L width head rest fits first remaining

/-- Frozen [`uninit_product_eqtype_cons_r`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L100-109). -/
theorem uninit_product_eqtype_cons_r (E : ExternalCtx) (L : LocalCtx)
    (width : Nat) (head : PackedType GF) (rest : List (PackedType GF))
    (fits : head.size ≤ width)
    (first : eqtype E L (packedUninit head.size) head)
    (remaining : eqtype E L (packedUninit (width - head.size)) (packedProduct rest)) :
    eqtype E L (packedUninit width) (packedProduct (head :: rest)) :=
  ⟨uninit_product_subtype_cons_r E L width head rest fits first.1 remaining.1,
    uninit_product_subtype_cons_l E L width head rest fits first.2 remaining.2⟩

/-- Frozen [`uninit_product_eqtype_cons_l`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uninit.v#L110-115). -/
theorem uninit_product_eqtype_cons_l (E : ExternalCtx) (L : LocalCtx)
    (width : Nat) (head : PackedType GF) (rest : List (PackedType GF))
    (fits : head.size ≤ width)
    (first : eqtype E L head (packedUninit head.size))
    (remaining : eqtype E L (packedProduct rest) (packedUninit (width - head.size))) :
    eqtype E L (packedProduct (head :: rest)) (packedUninit width) :=
  ⟨uninit_product_subtype_cons_l E L width head rest fits first.1 remaining.1,
    uninit_product_subtype_cons_r E L width head rest fits first.2 remaining.2⟩

/-- Published [T-uninit-prod](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=10).
Width is the sum of the ordered fields, with both contextual inclusions. -/
theorem uninit_product_eqtype (E : ExternalCtx) (L : LocalCtx) (widths : List Nat) :
    eqtype E L (packedUninit (GF := GF) widths.sum) (packedProduct (widths.map packedUninit)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.uninit_product_eqtype E L widths

/-- The width-zero unit instance. -/
theorem uninit_unit_eqtype (E : ExternalCtx) (L : LocalCtx) (width : Nat) (zero : width = 0) :
    eqtype E L (packedUninit (GF := GF) width) packedUnit :=
  zero.symm ▸ uninit_product_eqtype E L []

section Checks

variable (E : ExternalCtx) (L : LocalCtx)

example : eqtype E L (packedUninit (GF := GF) 0) (packedProduct []) :=
  uninit_product_eqtype E L []

example : eqtype E L (packedUninit (GF := GF) 4) (packedProduct [packedUninit 0, packedUninit 4]) :=
  uninit_product_eqtype E L [0, 4]

example : eqtype E L (packedUninit (GF := GF) 4) (packedProduct [packedUninit 4, packedUninit 0]) :=
  uninit_product_eqtype E L [4, 0]

example : eqtype E L (packedUninit (GF := GF) 6)
    (packedProduct [packedUninit 2, packedUninit 0, packedUninit 3, packedUninit 1]) :=
  uninit_product_eqtype E L [2, 0, 3, 1]

example : eqtype E L (packedUninit (GF := GF) 4)
    (packedProduct [packedUnit, packedUninit 3, packedUninit 1]) :=
  uninit_product_eqtype_cons_r E L 4 packedUnit _ (by change 0 ≤ 4; decide)
    (uninit_unit_eqtype E L 0 rfl) (uninit_product_eqtype E L [3, 1])

example (tid : NaInvPoolName) (q : Qp) (l : Location) :
    copyCellsAt (uninitOwnership 5 (GF := GF)) l q tid ⊣⊢
      copyCellsAt (uninitOwnership 2) l q tid ∗ copyCellsAt (uninitOwnership 3) (l.shift 2) q tid :=
  uninit_cells_split 2 3 tid q l

end Checks

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
