module

public import Silmaril.SSA.HeapTypicality.Reserved.Thms
public import Silmaril.SSA.MorphismCompleteness.Allocation

/-!
# The sequential heap schemas with variable points-to

Neel Krishnaswami's *ssa-v2*, §§4.1, 4.7–4.8 and 5.1 of
`notes/lab-assertions.md`. This generalizes Silmaril's
`SSA.RuleCorrespondence.HeapRule`, itself adapted from his concurrent
equation table. The original port is unchanged. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules

open _root_.SSA Nom Ref Std HeapTypicality
open Allocation (Cells)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
    (I : Implementation N) (C : Cells I.model)

/-- Interpret the common points-to formula. -/
def point (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) : Assn I.model Γ where
  sat γ := C.sat (((), I.model.val v γ), I.model.val l γ)
  smul_mem π γ _ h := by
    rw [I.model.val_smul, I.model.val_smul]
    exact C.smul_mem π _ _ h

/-- Existential quantification over the logical contents of the cell. -/
def occupied (l : Tm sig .pure Γ (.base .loc)) : Assn I.model Γ where
  sat γ := {w | ∃ b, w ∈ C.sat (((), b), I.model.val l γ)}
  smul_mem π γ _ h := by
    rw [I.model.val_smul]
    obtain ⟨b, hb⟩ := h
    exact ⟨π • b, C.smul_mem π _ _ hb⟩

/-- The alternative interpretation, using the existing reserved-cell implementation. -/
def reserved (N : Type) [DecidableEq N] [Infinite N] : Cells (Reserved.implementation N).model :=
  ⟨fun δ => {Reserved.cell δ.2 δ.1.2}, fun π δ _ h => h.symm ▸ Reserved.smul_cell π δ.2 δ.1.2⟩

/-- All thirteen heap schemas (I4) and exchange of separately specified actions (I3).
The machine, predicate and action specifications can vary. -/
inductive Rule (I : Implementation N) (C : Cells I.model) (G : Specs I.model) (P : Assn I.model Γ) :
    RTm I.model Γ k .reg → RTm I.model Γ k .reg → Prop
  | read (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm I.model (.base .val :: Γ) k .reg) :
      P.Entails ((point I C l w).star .top) →
      Rule I C G P (.op SEOp.read l r) (r.subst₁ w)
  | writeSame (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm I.model Γ k .reg) :
      P.Entails ((point I C l w).star .top) →
      Rule I C G P (.op SEOp.write (.pair l w) r.wk) r
  | writeWrite (l : Tm sig .pure Γ (.base .loc)) (w w' : Tm sig .pure Γ (.base .val))
      (r : RTm I.model Γ k .reg) :
      Rule I C G P (.op SEOp.write (.pair l w) (.op SEOp.write (.pair l.wk w'.wk) r.wk.wk))
        (.op SEOp.write (.pair l w') r.wk)
  | allocWrite (w w' : Tm sig .pure Γ (.base .val)) (r : RTm I.model (.base .loc :: Γ) k .reg) :
      Rule I C G P (.op SEOp.alloc w (.op SEOp.write (.pair (.var .z) w'.wk) r.wk))
        (.op SEOp.alloc w' r)
  | allocFree (w : Tm sig .pure Γ (.base .val)) (r : RTm I.model Γ k .reg) :
      Rule I C G P (.op SEOp.alloc w (.op SEOp.free (.var .z) r.wk.wk)) r
  | writeFree (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm I.model Γ k .reg) :
      Rule I C G P (.op SEOp.write (.pair l w) (.op SEOp.free l.wk r.wk.wk)) (.op SEOp.free l r.wk)
  | commute (f g : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (u : Tm sig .pure Γ (sig.esrc g))
      (e : Tm sig .pure Γ (G.sp f).G) (e' : Tm sig .pure Γ (G.sp g).G)
      (r : RTm I.model (sig.etrg g :: sig.etrg f :: Γ) k .reg) :
      P.Entails ((((G.sp f).preAt v e).star ((G.sp g).preAt u e')).star .top) →
      Rule I C G P (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap)))
  | allocNew (w : Tm sig .pure Γ (.base .val)) (r : RTm I.model (.base .loc :: Γ) k .reg) :
      Rule I C G P (.op SEOp.alloc w r) (.new (.inhale .unit (point I C (.var .z) w.wk).wk r.wk))
  | freeExhale (l : Tm sig .pure Γ (.base .loc)) (r : RTm I.model (.unit :: Γ) k .reg) :
      Rule I C G P (.op SEOp.free l r) (.exhale .unit (occupied I C l).wk r)
  | readObserve (l : Tm sig .pure Γ (.base .loc)) (r : RTm I.model (.base .val :: Γ) k .reg) :
      Rule I C G P (.op SEOp.read l r) (.observe (.base .val) (point I C l.wk (.var .z)) r)
  | writeHavoc (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
      (r : RTm I.model Γ k .reg) :
      Rule I C G P (.op SEOp.write (.pair l w) (RTm.havoc (occupied I C l.wk) r.wk)) (RTm.havoc (occupied I C l) r)
  | havocFree (l : Tm sig .pure Γ (.base .loc)) (r : RTm I.model Γ k .reg) :
      Rule I C G P (RTm.havoc (occupied I C l) (.op SEOp.free l r.wk)) (.op SEOp.free l r.wk)
  | writeRefill (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm I.model Γ k .reg) :
      Rule I C G P (.op SEOp.write (.pair l v) r.wk)
        (.exhale .unit (occupied I C l).wk (.inhale .unit (point I C l v).wk.wk r.wk.wk))
  | havocWrite (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm I.model Γ k .reg) :
      Rule I C G P (RTm.havoc (occupied I C l) (.op SEOp.write (.pair l v) r.wk))
        (.op SEOp.write (.pair l v) r.wk)

/-- As in the standard sequential table, admit equations at any stoup for
which both framed partial triples hold. Previous table entries are replaced. -/
def table (G : Specs I.model) : Specs I.model :=
  { G with ax := fun L r s P => Rule I C G P r s ∧ TypReg L r P ∧ TypReg L s P }

end Silmaril.SSA.MorphismCompleteness.CellRules
