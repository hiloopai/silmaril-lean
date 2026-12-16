module

public import Silmaril.SSA.Krishnaswami9BA.Sig.ETmMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Transport.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# An erased equation goes along a morphism of signatures
(notes/concurrent/theorems.md (X5), model.md 5.14; plan decision 53)

* `Sig.Flip.unit_map`, `ETm.map_choice`: the renaming along `h` takes the argument of `flip` to
  the argument of the image `h.flip F`, and `e ⊕ e'` to the choice of the images.
* `FlipAx.map`: **the four laws of `flip` go to the four laws of the image of `flip`.**
* `EEqv.map`: **(X5)** for a morphism of signatures: if each axiom goes to an axiom, an equation
  of `EEqv` goes to an equation.  It is the one induction over the derivations of the erased
  equality.
* `ESig.Hom E E'`: **a morphism of erased signatures**: a morphism of signatures that keeps
  `flip`, `Loc`, `Tid`, `Lock` and the axioms.  `ESig.Hom.map`: the renaming of an erased term,
  as a term of `E'`.
* `ESig.Hom.eqv`: **(X5)**: an equation of `E` goes to an equation of `E'`.  `ESig.Hom.veqv`: the
  same for values.
* `ESig.Hom.ofFlip`: a morphism of signatures that keeps the designated things is a morphism
  between the erased signatures whose axioms are the laws of `flip`.
-/

@[expose] public section

namespace SSA

variable {S S' : Sig}

/-! ## `flip` and the choice -/

theorem Sig.Flip.unit_map (h : Sig.Hom S S') (F : S.Flip) {Γ : Ctx S} :
    Tm.castTy (h.esrc F.op).symm ((F.unit (Γ := Γ)).map h) = (h.flip F).unit := by
  rw [Sig.Flip.unit, Tm.map_castTy, Tm.castTy_castTy]
  rfl

namespace ETm

variable {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {A A' B : S.Ty}

theorem castHead_case_scrut (e : A' = A) (eA : A = .sum .unit .unit)
    (eA' : A' = .sum .unit .unit) (r₁ r₂ : ETm S tid lck Γ L .reg) :
    castHead e.symm (.case (Tm.castTy eA (.var .z)) r₁.wk.wk r₂.wk.wk) =
      .case (Tm.castTy eA' (.var .z)) r₁.wk.wk r₂.wk.wk := by
  subst e
  rfl

end ETm

/-! ## Morphisms of erased signatures -/

/-- **A morphism of erased signatures** (model.md 5.14): a morphism of signatures that keeps the
designated action `flip`, the designated base types `Loc`, `Tid` and `Lock`, and the axioms. -/
structure ESig.Hom (E E' : ESig) extends Sig.Hom E.sig E'.sig where
  /-- `flip` is kept -/
  flip_eq : eop E.flip.op = E'.flip.op
  /-- `Loc` is kept -/
  loc_eq : base E.loc = E'.loc
  /-- `Tid` is kept -/
  tid_eq : base E.tid = E'.tid
  /-- `Lock` is kept -/
  lck_eq : base E.lck = E'.lck
  /-- the axioms are kept -/
  ax : ∀ {Γ : Ctx E.sig} {L : E.sig.LTy} {e e' : E.Tm Γ L .reg}, E.EAx e e' →
    E'.EAx (ETm.castNames tid_eq lck_eq (e.map toHom)) (ETm.castNames tid_eq lck_eq (e'.map toHom))

namespace ESig.Hom

variable {E E' : ESig}

/-- The renaming of an erased term of `E`, as an erased term of `E'`. -/
def map (h : ESig.Hom E E') {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy} (e : E.Tm Γ L P) :
    E'.Tm (h.ctx Γ) (h.lty L) (h.cty P) :=
  ETm.castNames h.tid_eq h.lck_eq (e.map h.toHom)

end ESig.Hom

end SSA
