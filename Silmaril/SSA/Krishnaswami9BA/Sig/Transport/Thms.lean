module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.Transport

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Transport.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

variable {S S' : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {A A' B : S.Ty}

/-- The renaming along a morphism takes `e ⊕ e'` to the choice of the images. -/
theorem map_choice (h : Sig.Hom S S') (F : S.Flip) (e e' : ETm S tid lck Γ L .reg) :
    (choice F e e').map h = choice (h.flip F) (e.map h) (e'.map h) :=
  proof_map_choice h F e e'

end ETm

namespace FlipAx

variable {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy}

theorem commute_cast {F : S.Flip} (g : S.EOp) {A B : S.Ty} (eA : S.etrg g = A)
    (eB : S.etrg F.op = B) (u : Tm S .pure Γ (S.esrc g))
    (e : ETm S tid lck (A :: B :: Γ) L .reg) :
    FlipAx F tid lck
      (.op F.op F.unit (ETm.castHead eB.symm (.op g (u.wk (B := B)) (ETm.castHead eA.symm e))))
      (.op g u (ETm.castHead eA.symm
        (.op F.op F.unit (ETm.castHead eB.symm (e.ren Ren.swap))))) :=
  proof_commute_cast g eA eB u e

/-- **The four laws of `flip` go to the four laws of the image of `flip`.** -/
theorem map (h : Sig.Hom S S') {F : S.Flip} {e e' : ETm S tid lck Γ L .reg}
    (H : FlipAx F tid lck e e') :
    FlipAx (h.flip F) (h.base tid) (h.base lck) (e.map h) (e'.map h) :=
  proof_map h H

end FlipAx

/-! ## (X5) for a morphism of signatures -/

namespace EEqv

variable {tid lck : S.Base}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop}
  {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A A' : S.Ty}

theorem castHead (e : A = A') {u u' : ETm S tid lck (A :: Γ) L P} (H : EEqv Ax u u') :
    EEqv Ax (ETm.castHead e u) (ETm.castHead e u') :=
  proof_castHead e H

theorem castNames {tid' lck' : S.Base} (ht : tid = tid') (hl : lck = lck')
    {Ax' : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid' lck' Γ L .reg → ETm S tid' lck' Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ L .reg}, Ax e e' →
      Ax' (ETm.castNames ht hl e) (ETm.castNames ht hl e'))
    {u u' : ETm S tid lck Γ L P} (H : EEqv Ax u u') :
    EEqv Ax' (ETm.castNames ht hl u) (ETm.castNames ht hl u') :=
  proof_castNames ht hl hA H

/-- **(X5), for a morphism of signatures.**  If each axiom goes to an axiom, an equation between
erased terms goes to an equation between their images. -/
theorem map (h : Sig.Hom S S')
    {Ax' : ∀ {Γ : Ctx S'} {L : S'.LTy}, ETm S' (h.base tid) (h.base lck) Γ L .reg →
      ETm S' (h.base tid) (h.base lck) Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ L .reg}, Ax e e' →
      Ax' (e.map h) (e'.map h))
    {u u' : ETm S tid lck Γ L P} (H : EEqv Ax u u') : EEqv Ax' (u.map h) (u'.map h) :=
  proof_map h hA H

end EEqv

namespace ESig.Hom

variable {E E' : ESig}

/-- **(X5).**  An equation between erased terms of `E` goes along a morphism to an equation
between their images, in `E'`: if `Γ | k : l ⊢ₑ e = e'` then `h Γ | k : h l ⊢ₑ h e = h e'`. -/
theorem eqv (h : ESig.Hom E E') {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy}
    {e e' : E.Tm Γ L P} (H : E.Eqv e e') : E'.Eqv (h.map e) (h.map e') :=
  proof_eqv h H

/-- (X5) for values: an equation between values goes along a morphism. -/
theorem veqv (h : ESig.Hom E E') {Γ : Ctx E.sig} {A : E.sig.Ty} {v v' : SSA.Tm E.sig .pure Γ A}
    (H : VEqv v v') : VEqv (v.map h.toHom) (v'.map h.toHom) :=
  H.map h.toHom

/-- A morphism of signatures that keeps `flip`, `Loc`, `Tid` and `Lock` is a morphism between the
erased signatures whose axioms are the four laws of `flip`. -/
def ofFlip (h : Sig.Hom S S') {flip : S.Flip} {flip' : S'.Flip} {loc tid lck : S.Base}
    {loc' tid' lck' : S'.Base} (hf : h.eop flip.op = flip'.op) (hl : h.base loc = loc')
    (ht : h.base tid = tid') (hk : h.base lck = lck') :
    ESig.Hom (ESig.ofFlip S flip loc tid lck) (ESig.ofFlip S' flip' loc' tid' lck') where
  toHom := h
  flip_eq := hf
  loc_eq := hl
  tid_eq := ht
  lck_eq := hk
  ax := by
    intro Γ L e e' H
    subst ht hk
    obtain ⟨op', s', t'⟩ := flip'
    subst hf
    exact FlipAx.map h H

end ESig.Hom

end SSA
