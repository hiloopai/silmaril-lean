module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETmMap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Transport.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S S' : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ : Ctx S} {L : S.LTy} {A A' B : S.Ty}

theorem castHead_case_scrut (e : A' = A) (eA : A = .sum .unit .unit)
    (eA' : A' = .sum .unit .unit) (r₁ r₂ : ETm 𝒩 Γ L .reg) :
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

end SSA.Designated
