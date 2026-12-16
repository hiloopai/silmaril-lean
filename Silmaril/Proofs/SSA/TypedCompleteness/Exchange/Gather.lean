module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Allocate
public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains.Proofs (ren_comp)

variable (P Q : Assn (model N) (X :: X :: Γ)) (r : R N (X :: X :: Γ) A)

-- Generate both names before adding either singleton. The first
-- potential witness refers to the older name, the second to the newer.
@[expose] noncomputable def leftPost : Assn (model N) (X :: X :: X :: Γ) := P.ren Ren.wk.lift

@[expose] noncomputable def rightPost : Assn (model N) (X :: X :: X :: Γ) := Q.ren Ren.wk.lift.lift

@[expose] def skip : Ren (X :: X :: Γ) (X :: X :: X :: X :: Γ) :=
  (Ren.wk.comp Ren.wk).lift.lift

@[expose] noncomputable def addBoth : R N (X :: X :: Γ) A :=
  .inhale X (leftPost P) (.inhale X ((rightPost Q).ren Ren.wk.lift) (r.ren skip))

@[expose] noncomputable def spread : R N Γ A :=
  generate P (generate (rightPost Q) r)

private theorem spread_shape : spread P Q r = .new (.inhale X P
    (.new ((RTm.inhale X ((rightPost Q).ren Ren.wk.lift) (r.ren skip)).ren Ren.swap))) := by
  simp only [spread, generate, RTm.ren, rightPost, skip, Assn.ren_ren, ren_comp]
  congr 5 <;> funext B x <;> cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem bothAcross (hr : Across r) : Across (addBoth P Q r) :=
  fun _ => inhaleTy _ (inhaleTy _ (across_ren hr skip _))

theorem gather (hr : Across r) : Eql (spread P Q r) (.new (.new (addBoth P Q r))) := by
  rw [spread_shape]
  let t : R N (X :: X :: X :: Γ) A :=
    .inhale X ((rightPost Q).ren Ren.wk.lift) (r.ren skip)
  have ht : Across t := fun _ => inhaleTy _ (across_ren hr skip _)
  have e : Eql (.new (.inhale X (P.ren Ren.wk.lift) t)) (.inhale X P (.new (t.ren Ren.swap))) :=
    .newCommInhale (newTy (inhaleTy _ (here ht))) (inhaleTy _ (newTy (ht Ren.swap)))
  exact newEq e.symmReg

-- Exchange the two independent inhales within a fixed pair of names.
@[expose] noncomputable def addReverse : R N (X :: X :: Γ) A :=
  .inhale X (rightPost Q) (.inhale X ((leftPost P).ren Ren.wk.lift) ((r.ren skip).ren Ren.swap))

private theorem reverse_shape : (addReverse P Q r).ren Ren.swap = addBoth Q P (r.ren Ren.swap) := by
  simp only [addReverse, addBoth, leftPost, rightPost, skip, RTm.ren, Assn.ren_ren, ren_comp]
  congr 3 <;> funext B x <;> cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem commute (hr : Across r) : Eql (spread P Q r) (spread Q P (r.ren Ren.swap)) := by
  have ha := here (bothAcross P Q r hr)
  have hb : Ty (addReverse P Q r) := inhaleTy _ (inhaleTy _ (across_ren hr skip Ren.swap))
  have hi : Eql (addBoth P Q r) (addReverse P Q r) := .inhaleInhale ha hb
  have swap : Across (r.ren Ren.swap) := across_ren hr Ren.swap
  have hs := here (bothAcross Q P _ swap)
  have he := reverse_shape P Q r
  have hn := Der.newCommNew (newTy (newTy hb)) (newTy (newTy (he.symm ▸ hs)))
  rw [he] at hn
  exact (gather P Q r hr).transReg ((newEq (newEq hi)).transReg
    (hn.transReg (gather Q P _ swap).symmReg))

end SSA.TypedCompleteness.Exchange.Proofs
