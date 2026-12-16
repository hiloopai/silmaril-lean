module

public import Silmaril.SSA.LocalDivergence.Relay.Paint.Thms

/-!
# Resource products under replacement of a relay credential

The tables and configurations use Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Painted
open Nom Pool SepAlg
open scoped ProdAlg

variable {y : ℤ} {c : Credit} {T : Tbl ℤ World Formula} {p z : PartR} {D : Finset ℤ}

theorem agree (y : ℤ) (c : Credit) (h : T.Agree z) :
    (tblPaint y c T).Agree (paint y c z) := by
  constructor
  · intro a
    simp only [paint, h.hdls, tblPaint, mapEntries]
    cases T.th.val a <;> rfl
  · intro a
    simp only [paint, tblPaint, mapEntries, h.cells]
    cases T.lk.val a with
    | none => rfl
    | some e =>
      obtain ⟨R, s⟩ := e
      cases s <;> rfl
  · intro a Q he
    obtain ⟨⟨R, s⟩, hs, eq⟩ := Option.map_eq_some_iff.mp he
    cases s with
    | running => cases eq; exact h.runs a R hs
    | stopped => cases eq
  · intro a Q p he
    obtain ⟨⟨R, s⟩, hs, eq⟩ := Option.map_eq_some_iff.mp he
    cases s with
    | running => cases eq
    | stopped q => exact h.stopped a R q hs

theorem paint_eq_of_fresh (hp : y ∉ supp p) : paint y c p = p := by
  apply paint_eq_of_none
  apply FMap.val_eq_none
  intro hy
  apply hp
  obtain ⟨w, hd, cl, rt⟩ := p
  rw [supp_prod, supp_prod, supp_prod]
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (FMap.dom_subset_supp cl hy)))

theorem tblPaint_eq_of_fresh (h : Supports (↑D : Set ℤ) T) (hy : y ∉ D) :
    tblPaint y c T = T := by
  have hl : (tblPaint y c T).lk = T.lk := by
    apply FMap.ext_val
    funext a
    rw [tblPaint_lk]
    cases he : T.lk.val a with
    | none => rfl
    | some entry =>
      obtain ⟨f, e⟩ := entry
      obtain ⟨ha, _, hs⟩ := Tbl.supports_lk h he
      have hne : a ≠ y := fun eq => hy (eq ▸ ha)
      cases e with
      | held => simp [paintLock, paintFormula, paintLockState, hne]
      | free p =>
        have hp : y ∉ supp p := fun he => hy (LockE.supp_of_free hs he)
        simp [paintLock, paintFormula, paintLockState, hne, paint_eq_of_fresh hp]
  have ht : (tblPaint y c T).th = T.th := by
    apply FMap.ext_val
    funext a
    rw [tblPaint_th]
    cases he : T.th.val a with
    | none => rfl
    | some entry =>
      obtain ⟨f, e⟩ := entry
      cases e with
      | running => rfl
      | stopped p =>
        have hp : y ∉ supp p := fun hm => hy (ThrE.supp_of_stopped (Tbl.supports_th h he).2.2 hm)
        simp [paintThread, paintThreadState, paint_eq_of_fresh hp]
  exact congrArg₂ Tbl.mk hl ht

variable {X : Type} {σ τ : Config X}

theorem refl [Nominal ℤ X] (h : Supports (↑D : Set ℤ) σ) (hy : y ∉ D) :
    Painted y c σ σ := by
  refine ⟨(tblPaint_eq_of_fresh (Cfg.supports_tbl h) hy).symm, ?_, rfl,
    (paint_eq_of_fresh (fun hm => hy (Cfg.supp_rest h hm))).symm, ?_⟩
  · intro a
    cases he : σ.pool.val a with
    | none => rfl
    | some entry =>
      obtain ⟨k, p⟩ := entry
      have hp : y ∉ supp p := fun hm => hy ((Cfg.supports_thr h he).2.2 hm)
      simp only [Option.map_some, paint_eq_of_fresh hp]
  · intro a
    cases he : σ.out.val a with
    | none => rfl
    | some entry =>
      obtain ⟨x, p⟩ := entry
      have hp : y ∉ supp p := fun hm => hy ((Cfg.supports_out h he).2.2 hm)
      simp only [Option.map_some, paint_eq_of_fresh hp]

theorem part (h : Painted y c σ τ) (g : PartR) (i : Slot ℤ) :
    τ.part (paint y c g) i = paint y c (σ.part g i) := by
  cases i with
  | env => rfl
  | rest => exact h.rest
  | thr t =>
    simp only [Cfg.part, h.pool]
    cases σ.pool.val t <;> simp
  | out t =>
    simp only [Cfg.part, h.out]
    cases σ.out.val t <;> simp
  | tok t =>
    simp only [Cfg.part, Cfg.tokPart, h.tok, optTok]
    cases σ.tok.val t <;> simp
  | lock a =>
    simp only [Cfg.part, h.tbl, tblPaint_lk]
    cases σ.lk.val a with
    | none => simp
    | some entry =>
      obtain ⟨f, e⟩ := entry
      cases e <;> simp [paintLock, paintLockState, LockE.part]
  | ent a =>
    simp only [Cfg.part, h.tbl, tblPaint_th]
    cases σ.th.val a with
    | none => simp
    | some entry =>
      obtain ⟨f, e⟩ := entry
      cases e <;> simp [paintThread, paintThreadState, ThrE.part]

end SSA.LocalDivergence.Relay.Proofs.Painted
