module

public import Silmaril.SSA.LocalDivergence.Relay.Paint.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Painted

/-!
# Configuration updates and resource products under credential replacement

In Neel Krishnaswami's pool calculus, the resource product of any set of
slots is preserved up to the same replacement. The two pools may have
different thread trees. See NOTICES/KrishnaswamiSSA for attribution and
source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg
open scoped ProdAlg

variable {y : ℤ} {c : Credit} {T : Tbl ℤ World Formula} {g p z : PartR} {D : Finset ℤ}

theorem paint_eq_of_fresh (hp : y ∉ supp p) : paint y c p = p :=
  Proofs.Painted.paint_eq_of_fresh hp

theorem tblPaint_eq_of_fresh (h : Supports (↑D : Set ℤ) T) (hy : y ∉ D) :
    tblPaint y c T = T :=
  Proofs.Painted.tblPaint_eq_of_fresh h hy

/-- The changed table and the changed whole agree on all handles, cells and run tokens. -/
theorem tblPaint_agree (y : ℤ) (c : Credit) (h : T.Agree z) :
    (tblPaint y c T).Agree (paint y c z) :=
  Proofs.Painted.agree y c h

namespace Painted

variable {X : Type} {σ τ : Config X} {t : ℤ}

/-- Replacement at a fresh name leaves the original configuration related to itself. -/
theorem refl [Nominal ℤ X] (h : Supports (↑D : Set ℤ) σ) (hy : y ∉ D) :
    Painted y c σ σ :=
  Proofs.Painted.refl h hy

/-- A source thread has a corresponding target thread with the replaced part. -/
theorem lookup (h : Painted y c σ τ) {k : Code X} (ht : σ.pool.val t = some (k, p)) :
    ∃ k', τ.pool.val t = some (k', paint y c p) := by
  have he : (τ.pool.val t).map Prod.snd = some (paint y c p) := by rw [h.pool, ht]; rfl
  obtain ⟨⟨k', p'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨k', hp⟩

theorem lookupOut (h : Painted y c σ τ) {x : X} (ht : σ.out.val t = some (x, p)) :
    τ.out.val t = some (x, paint y c p) := by
  rw [h.out, ht]; rfl

theorem pool_dom (h : Painted y c σ τ) : τ.pool.dom = σ.pool.dom := by
  ext a
  have he := congrArg (· ≠ none) (h.pool a)
  simpa only [FMap.hdom, ne_eq, Option.map_eq_none_iff] using Iff.of_eq he

theorem out_dom (h : Painted y c σ τ) : τ.out.dom = σ.out.dom := by
  ext a
  simp only [FMap.hdom, h.out, ne_eq, Option.map_eq_none_iff]

theorem slots (h : Painted y c σ τ) : τ.slots = σ.slots := by
  rw [Cfg.slots, Cfg.slots, h.pool_dom, h.out_dom, h.tok, h.tbl]
  rfl

theorem withTbl (h : Painted y c σ τ) (T : Tbl ℤ World Formula) :
    Painted y c (σ.withTbl T) (τ.withTbl (tblPaint y c T)) :=
  ⟨rfl, h.pool, h.tok, h.rest, h.out⟩

theorem setThr (h : Painted y c σ τ) (t : ℤ) (k k' : Code X) (p : PartR) :
    Painted y c (σ.setThr t k p) (τ.setThr t k' (paint y c p)) := by
  refine ⟨h.tbl, fun a => ?_, h.tok, h.rest, h.out⟩
  by_cases ha : a = t <;> simp [Cfg.setThr, ha, h.pool]

theorem dropThr (h : Painted y c σ τ) (t : ℤ) :
    Painted y c (σ.dropThr t) (τ.dropThr t) := by
  refine ⟨h.tbl, fun a => ?_, h.tok, h.rest, h.out⟩
  by_cases ha : a = t <;> simp [Cfg.dropThr, ha, h.pool]

theorem setTok (h : Painted y c σ τ) (t : ℤ) (Q : Formula) :
    Painted y c (σ.setTok t Q) (τ.setTok t Q) :=
  ⟨h.tbl, h.pool, congrArg (·.insert t Q) h.tok, h.rest, h.out⟩

theorem dropTok (h : Painted y c σ τ) (t : ℤ) :
    Painted y c (σ.dropTok t) (τ.dropTok t) :=
  ⟨h.tbl, h.pool, congrArg (·.erase t) h.tok, h.rest, h.out⟩

theorem putTok (h : Painted y c σ τ) (t : ℤ) (o : Option Formula) :
    Painted y c (σ.putTok t o) (τ.putTok t o) := by
  cases o with
  | none => exact h.dropTok t
  | some Q => exact h.setTok t Q

theorem putOut (h : Painted y c σ τ) (t : ℤ) (x : X) (p : PartR) :
    Painted y c (σ.putOut t x p) (τ.putOut t x (paint y c p)) := by
  refine ⟨h.tbl, h.pool, h.tok, h.rest, fun a => ?_⟩
  by_cases ha : a = t <;> simp [Cfg.putOut, ha, h.out]

theorem dropOut (h : Painted y c σ τ) (t : ℤ) :
    Painted y c (σ.dropOut t) (τ.dropOut t) := by
  refine ⟨h.tbl, h.pool, h.tok, h.rest, fun a => ?_⟩
  by_cases ha : a = t <;> simp [Cfg.dropOut, ha, h.out]

theorem setRest (h : Painted y c σ τ) (p : PartR) :
    Painted y c (σ.setRest p) (τ.setRest (paint y c p)) :=
  ⟨h.tbl, h.pool, h.tok, rfl, h.out⟩

/-- Replacement acts pointwise on slots, including the environment slot. -/
theorem part (h : Painted y c σ τ) (g : PartR) (i : Slot ℤ) :
    τ.part (paint y c g) i = paint y c (σ.part g i) :=
  Proofs.Painted.part h g i

/-- Products over any selection of slots survive replacement if the environment is unchanged. -/
theorem bigJoin (h : Painted y c σ τ) (hg : paint y c g = g)
    {s : Finset (Slot ℤ)} (hp : BigJoin (σ.part g) s z) :
    BigJoin (τ.part g) s (paint y c z) := by
  have hj := BigJoin.map (paint y c) (paint_emp y c) (fun _ _ _ => paint_join y c) hp
  exact BigJoin.congr (fun i _ => by rw [← h.part, hg]) hj

/-- The new whole has the same register. Semantic validity of each target table entry
is a separate hypothesis because certificate levels depend on the new credential. -/
theorem fitsAt (h : Painted y c σ τ) (hg : paint y c g = g)
    (hf : FitsAt sem σ g z) (good : τ.toTbl.Good sem) : FitsAt sem τ g (paint y c z) := by
  refine ⟨?_, h.tbl.symm ▸ tblPaint_agree y c hf.agree, good, ?_⟩
  · rw [h.slots]; exact h.bigJoin hg hf.prod
  · rw [h.pool_dom, h.out_dom]; exact hf.out

theorem fits (h : Painted y c σ τ) (hg : paint y c g = g)
    (hf : Fits sem σ g) (good : τ.toTbl.Good sem) : Fits sem τ g := by
  obtain ⟨z, hz⟩ := hf
  exact ⟨paint y c z, h.fitsAt hg hz good⟩

end Painted

end SSA.LocalDivergence.Relay
