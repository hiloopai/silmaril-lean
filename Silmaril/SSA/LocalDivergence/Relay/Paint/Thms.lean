module

public import Silmaril.SSA.LocalDivergence.Relay.Paint.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Paint

/-!
# Credential replacement and pool resources

Replacement preserves joins in Neel Krishnaswami's pool calculus.
A finite capacity adds no names to any part. See NOTICES/KrishnaswamiSSA
for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg
open scoped ProdAlg

section Parts
variable (y : ℤ) (c : Credit)

@[simp] theorem paint_fst (p : PartR) : (paint y c p).1 = p.1 := rfl

@[simp] theorem paint_handles (p : PartR) : (paint y c p).2.1 = p.2.1 := rfl

@[simp] theorem paint_runs (p : PartR) : (paint y c p).2.2.2 = p.2.2.2 := rfl

@[simp] theorem paint_cells (p : PartR) (a : ℤ) :
    (paint y c p).2.2.1.val a = (p.2.2.1.val a).map (paintCell y c a) := rfl

@[simp] theorem paintCell_full (a : ℤ) (b : Bool) (f : Formula) :
    paintCell y c a (LCell.full b f) = LCell.full b (paintFormula y c a f) := rfl

@[simp] theorem paintCell_setHeld (a : ℤ) (d : LCell Formula) (b : Bool) :
    paintCell y c a (d.setHeld b) = (paintCell y c a d).setHeld b := rfl

@[simp] theorem paintCell_fraction (a : ℤ) (i : ℕ) (b : Bool) (f : Formula) :
    paintCell y c a (fraction i b f) = fraction i b (paintFormula y c a f) := rfl

@[simp] theorem paintCell_of_ne {a : ℤ} (h : a ≠ y) (d : LCell Formula) :
    paintCell y c a d = d := by simp [paintCell, paintFormula, h]

@[simp] theorem paint_emp : paint y c emp = emp :=
  Proofs.Paint.paint_eq_of_none y c rfl

@[simp] theorem paint_hdl (a : ℤ) (f : Formula) :
    paint y c (hdl World a f) = hdl World a f :=
  Proofs.Paint.paint_eq_of_none y c rfl

@[simp] theorem paint_runTok (a : ℤ) (f : Formula) :
    paint y c (runTok World a f) = runTok World a f :=
  Proofs.Paint.paint_eq_of_none y c rfl

@[simp] theorem paint_cell (a : ℤ) (d : LCell Formula) :
    paint y c (cell World a d) = cell World a (paintCell y c a d) :=
  Proofs.Paint.paint_cell y c a d

@[simp] theorem paint_seal (d : Credit) (i : ℕ) :
    paint y c (sealPart y d i) = sealPart y c i := by simp [sealPart, paintFormula]

theorem paint_join {p q z : PartR} (h : Join p q z) :
    Join (paint y c p) (paint y c q) (paint y c z) :=
  Proofs.Paint.paint_join y c h

/-- Replacing a key by a finite capacity can only remove names. -/
theorem supp_paint (n : ℕ) (p : PartR) : supp (𝔸 := ℤ) (paint y (.inl n) p) ⊆ supp p :=
  Proofs.Paint.supp_paint y n p

end Parts

variable {y : ℤ} {c : Credit}

theorem paint_eq_of_none {p : PartR} (h : p.2.2.1.val y = none) : paint y c p = p :=
  Proofs.Paint.paint_eq_of_none y c h

@[simp] theorem paint_handling {wire : ℤ} {i : ℕ} {b : Bool} (h : wire ≠ y) :
    paint y c (handling wire i b) = handling wire i b := by
  rw [handling, paint_cell, paintCell_of_ne y c h]

@[simp] theorem paint_badge {ℓ a x : ℤ} {k : ℕ} (h : ℓ ≠ y) :
    paint y c (badge ℓ a x k) = badge ℓ a x k := by
  rw [badge, paint_cell, paintCell_of_ne y c h]

section Tables
variable (y : ℤ) (c : Credit) (T : Tbl ℤ World Formula) (a : ℤ)

@[simp] theorem tblPaint_lk :
    (tblPaint y c T).lk.val a = (T.lk.val a).map (paintLock y c a) := rfl

@[simp] theorem tblPaint_th :
    (tblPaint y c T).th.val a = (T.th.val a).map (paintThread y c) := rfl

@[simp] theorem tblPaint_lkIns (e : Formula × LockE PartR) :
    tblPaint y c (T.lkIns a e) = (tblPaint y c T).lkIns a (paintLock y c a e) := by
  simp only [tblPaint, Tbl.lkIns, Proofs.Paint.map_insert]

@[simp] theorem tblPaint_lkDel :
    tblPaint y c (T.lkDel a) = (tblPaint y c T).lkDel a := by
  simp only [tblPaint, Tbl.lkDel, Proofs.Paint.map_erase]

@[simp] theorem tblPaint_thIns (e : Formula × ThrE PartR) :
    tblPaint y c (T.thIns a e) = (tblPaint y c T).thIns a (paintThread y c e) := by
  simp only [tblPaint, Tbl.thIns, Proofs.Paint.map_insert]

@[simp] theorem tblPaint_thDel :
    tblPaint y c (T.thDel a) = (tblPaint y c T).thDel a := by
  simp only [tblPaint, Tbl.thDel, Proofs.Paint.map_erase]

end Tables
end SSA.LocalDivergence.Relay
