module

public import Silmaril.SSA.LocalDivergence.Relay.Painted.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs

/-!
# Transport of lock and fork actions in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.StepPaint
open Nom Pool SepAlg

variable {T T' : Tbl ℤ World Formula} {ℓ a : ℤ} {R Q : Formula} {p p' r : PartR}

theorem paint_newlock (y : ℤ) (c : Credit) (ha : TAct sem T p (.newlock ℓ R r) T' p')
    (hr : paint y c r ∈ sem (paintFormula y c ℓ R)) :
    TAct sem (tblPaint y c T) (paint y c p) (.newlock ℓ (paintFormula y c ℓ R) (paint y c r))
      (tblPaint y c T') (paint y c p') := by
  cases ha with
  | newlock _ _ _ _ he _ hj hc =>
    rw [tblPaint_lkIns]
    refine TAct.newlock _ _ _ (precise _) ?_ hr (paint_join y c hj) ?_
    · simp only [tblPaint_lk, he, Option.map_none]
    · simpa only [paint_cell, paintCell_full] using paint_join y c hc

theorem paint_acquire (y : ℤ) (c : Credit) (ha : TAct sem T p (.acquire ℓ r) T' p') :
    TAct sem (tblPaint y c T) (paint y c p) (.acquire ℓ (paint y c r))
      (tblPaint y c T') (paint y c p') := by
  cases ha with
  | acquire _ cl _ hb hc he hc' hj =>
    rw [tblPaint_lkIns]
    have hcell := paint_join y c hc
    rw [paint_cell] at hcell
    refine TAct.acquire _ (paintCell y c ℓ cl) _ hb hcell ?_ ?_ (paint_join y c hj)
    · rw [tblPaint_lk, he]; rfl
    · simpa only [paint_cell, paintCell_setHeld] using paint_join y c hc'

theorem paint_release (y : ℤ) (c : Credit) (ha : TAct sem T p (.release ℓ r) T' p')
    (hℓ : ℓ ≠ y) (hr : paint y c r = r) :
    TAct sem (tblPaint y c T) (paint y c p) (.release ℓ (paint y c r))
      (tblPaint y c T') (paint y c p') := by
  cases ha with
  | release _ cl _ hb hc he hm hj hc' =>
    rw [tblPaint_lkIns]
    refine TAct.release _ (paintCell y c ℓ cl) _ hb ?_ ?_ ?_ (paint_join y c hj) ?_
    · simpa only [paint_cell] using paint_join y c hc
    · rw [tblPaint_lk, he]; rfl
    · simpa only [paintCell_of_ne y c hℓ, hr] using hm
    · simpa only [paint_cell, paintCell_setHeld] using paint_join y c hc'

theorem paint_fork (y : ℤ) (c : Credit) (ha : TAct sem T p (.fork a Q) T' p') :
    TAct sem (tblPaint y c T) (paint y c p) (.fork a Q) (tblPaint y c T') (paint y c p') := by
  cases ha with
  | fork _ _ he hj =>
    rw [tblPaint_thIns]
    refine TAct.fork _ _ ?_ ?_
    · simp only [tblPaint_th, he, Option.map_none]
    · simpa only [paint_hdl] using paint_join y c hj

variable {X : Type} {σ τ : Config X} {y t : ℤ} {c : Credit} {g : PartR}

theorem step_spawn {child next : Code X} {pc pp z : PartR}
    (h : Painted y c σ τ) (hg : paint y c g = g)
    (ht : τ.pool.val t = some (spawn R child next, paint y c p))
    (hr : paint y c pc ∈ sem R) (hj : Join pc pp p) (hx : a ∉ σ.pool.dom) (ho : a ∉ σ.out.dom)
    (ha : TAct sem σ.toTbl pp (.fork a .done) T' p')
    (hz : BigJoin (σ.part g) σ.slots z) (hf : a ∉ z.2.2.2.dom) :
    Step engine sem τ g t {a} {a}
      ((((τ.setThr a child (paint y c pc)).withTbl (tblPaint y c T')).setThr t
        next (paint y c p')).setTok a .done) := by
  have hp := h.bigJoin hg hz
  rw [← h.slots] at hp
  refine Step.fork ht (precise _) hr (paint_join y c hj) ?_ ?_ ?_ hp hf
  · rwa [h.pool_dom]
  · rwa [h.out_dom]
  · rw [h.tbl]
    exact paint_fork y c ha

end SSA.LocalDivergence.Relay.Proofs.StepPaint
