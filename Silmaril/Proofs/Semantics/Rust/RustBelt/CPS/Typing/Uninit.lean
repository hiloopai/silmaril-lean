module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Uninit.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS
open Operational (Location)
open Typing Typing.Packed
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem uninit_cell_width : (packedUninitCell (GF := GF)).size = 1 := rfl

theorem packed_uninit_size (width : Nat) : (packedUninit (GF := GF) width).size = width := by
  unfold packedUninit
  rw [packed_product_size]
  simp [uninit_cell_width]

private theorem product2_length_ownership (a b : PackedType GF) (tid : NaInvPoolName)
    (aLength : ∀ vs, a.own tid vs ⊣⊢ uninitOwnership a.size tid vs)
    (bLength : ∀ vs, b.own tid vs ⊣⊢ uninitOwnership b.size tid vs)
    (vs : List Value) :
    product2Ownership a b tid vs ⊣⊢ uninitOwnership (a.size + b.size) tid vs := by
  unfold product2Ownership
  constructor
  · iintro ⟨%xs, %ys, %shape, Hxs, Hys⟩
    ihave Hhead := (aLength xs).mp $$ Hxs
    ihave Htail := (bLength ys).mp $$ Hys
    iunfold uninitOwnership at Hhead
    iunfold uninitOwnership at Htail
    icases Hhead with %headLength
    icases Htail with %tailLength
    iunfold uninitOwnership
    ipureintro
    simp [shape, headLength, tailLength]
  · iunfold uninitOwnership
    iintro %length
    iexists (vs.take a.size), (vs.drop a.size)
    isplit
    · ipureintro
      exact (List.take_append_drop a.size vs).symm
    · isplitl []
      · iapply (aLength _).mpr
        iunfold uninitOwnership
        ipureintro
        rw [List.length_take]
        omega
      · iapply (bLength _).mpr
        iunfold uninitOwnership
        ipureintro
        rw [List.length_drop]
        omega

theorem packed_uninit_own (width : Nat) (tid : NaInvPoolName) (vs : List Value) :
    (packedUninit (GF := GF) width).own tid vs ⊣⊢ uninitOwnership width tid vs := by
  induction width generalizing vs with
  | zero =>
    change unitOwnership tid vs ⊣⊢ uninitOwnership 0 tid vs
    rw [uninit_ownership_zero]
    exact .rfl
  | succ width ih =>
    change product2Ownership (packedUninitCell (GF := GF)) (packedUninit width) tid vs ⊣⊢ _
    have tailLength (ys : List Value) :
        (packedUninit (GF := GF) width).own tid ys ⊣⊢ uninitOwnership (packedUninit (GF := GF) width).size tid ys := by
      rw [packed_uninit_size]
      exact ih ys
    have step := product2_length_ownership packedUninitCell (packedUninit width) tid (fun _ => .rfl) tailLength vs
    simpa only [packed_uninit_size, uninit_cell_width, Nat.succ_eq_add_one, Nat.add_comm] using step

/-- Convert the same owned vector without changing its cells or fraction. -/
private theorem copy_cells_ownership (a b : Ownership GF) (tid : NaInvPoolName)
    (q : Qp) (l : Location)
    (own : ∀ vs, a tid vs ⊣⊢ b tid vs) :
    copyCellsAt a l q tid ⊣⊢ copyCellsAt b l q tid := by
  unfold copyCellsAt
  constructor
  · iintro ⟨%vs, Hcells, Hown⟩
    iexists vs
    iframe Hcells
    iapply (own vs).mp $$ Hown
  · iintro ⟨%vs, Hcells, Hown⟩
    iexists vs
    iframe Hcells
    iapply (own vs).mpr $$ Hown

theorem uninit_cells_split (m n : Nat) (tid : NaInvPoolName) (q : Qp)
    (l : Location) :
    copyCellsAt (uninitOwnership (m + n) (GF := GF)) l q tid ⊣⊢
      copyCellsAt (uninitOwnership m) l q tid ∗
      copyCellsAt (uninitOwnership n) (l.shift m) q tid := by
  let a := packedUninit (GF := GF) m
  let b := packedUninit (GF := GF) n
  have aSize : a.size = m := packed_uninit_size m
  have bSize : b.size = n := packed_uninit_size n
  have dimensions (vs : List Value) :
      product2Ownership a b tid vs ⊣⊢ uninitOwnership (m + n) tid vs := by
    have sizeA ys : a.own tid ys ⊣⊢ uninitOwnership a.size tid ys := by
      rw [aSize]
      exact packed_uninit_own m tid ys
    have sizeB ys : b.own tid ys ⊣⊢ uninitOwnership b.size tid ys := by
      rw [bSize]
      exact packed_uninit_own n tid ys
    simpa only [aSize, bSize] using product2_length_ownership a b tid sizeA sizeB vs
  refine (copy_cells_ownership _ _ tid q l dimensions).symm.trans ((split_prod_mt a b tid q l).trans ?_)
  rw [aSize]
  exact sep_congr (copy_cells_ownership _ _ tid q l (packed_uninit_own m tid))
    (copy_cells_ownership _ _ tid q (l.shift m) (packed_uninit_own n tid))

private theorem same_type (E : ExternalCtx) (L : LocalCtx) (ty : PackedType GF) : eqtype E L ty ty :=
  ⟨subtype_refl E L ty, subtype_refl E L ty⟩

private theorem eqtype_trans (E : ExternalCtx) (L : LocalCtx) {a b c : PackedType GF}
    (ab : eqtype E L a b) (bc : eqtype E L b c) : eqtype E L a c :=
  ⟨subtype_trans E L a b c ab.1 bc.1, subtype_trans E L c b a bc.2 ab.2⟩

theorem uninit_product2_eqtype (E : ExternalCtx) (L : LocalCtx) (m n : Nat) :
    eqtype E L (packedUninit (GF := GF) (m + n)) (packedProduct2 (packedUninit m) (packedUninit n)) := by
  let a := packedUninit (GF := GF) m
  let b := packedUninit (GF := GF) n
  have flatten : eqtype E L (packedProduct [a, b]) (packedUninit (m + n)) := by
    unfold a b packedUninit
    rw [← List.replicate_append_replicate (n := m) (m := n)]
    exact prod_app E L _ _
  have removeUnit : eqtype E L (packedProduct [a, b]) (packedProduct2 a b) :=
    product2_proper E L _ _ _ _ (same_type E L a) (prod2_unit_rightid E L b)
  exact eqtype_trans E L ⟨flatten.2, flatten.1⟩ removeUnit

theorem uninit_product_subtype_cons_r (E : ExternalCtx) (L : LocalCtx)
    (width : Nat) (head : PackedType GF) (rest : List (PackedType GF))
    (fits : head.size ≤ width)
    (first : subtype E L (packedUninit head.size) head)
    (remaining : subtype E L (packedUninit (width - head.size)) (packedProduct rest)) :
    subtype E L (packedUninit width) (packedProduct (head :: rest)) := by
  have split := uninit_product2_eqtype (GF := GF) E L head.size (width - head.size)
  have exactWidth : head.size + (width - head.size) = width := by omega
  rw [exactWidth] at split
  exact subtype_trans E L _ _ _ split.1 (product2_mono E L _ _ _ _ first remaining)

theorem uninit_product_subtype_cons_l (E : ExternalCtx) (L : LocalCtx)
    (width : Nat) (head : PackedType GF) (rest : List (PackedType GF))
    (fits : head.size ≤ width)
    (first : subtype E L head (packedUninit head.size))
    (remaining : subtype E L (packedProduct rest) (packedUninit (width - head.size))) :
    subtype E L (packedProduct (head :: rest)) (packedUninit width) := by
  have split := uninit_product2_eqtype (GF := GF) E L head.size (width - head.size)
  have exactWidth : head.size + (width - head.size) = width := by omega
  rw [exactWidth] at split
  exact subtype_trans E L _ _ _ (product2_mono E L _ _ _ _ first remaining) split.2

theorem uninit_product_eqtype (E : ExternalCtx) (L : LocalCtx) (widths : List Nat) :
    eqtype E L (packedUninit (GF := GF) widths.sum) (packedProduct (widths.map packedUninit)) := by
  induction widths with
  | nil => exact same_type E L packedUnit
  | cons width widths ih =>
    change eqtype E L (packedUninit (width + widths.sum))
      (packedProduct2 (packedUninit width) (packedProduct (widths.map packedUninit)))
    exact eqtype_trans E L (uninit_product2_eqtype E L width widths.sum)
      (product2_proper E L _ _ _ _ (same_type E L _) ih)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
