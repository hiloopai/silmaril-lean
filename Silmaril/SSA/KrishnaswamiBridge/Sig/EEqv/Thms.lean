module

public import Silmaril.SSA.Krishnaswami9BA.Sig.EEqv.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Sig.Des.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/EEqv.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

namespace Structured

/-- **An erased signature** (syntax.md 1.1): the base types, the pure instructions and the
actions; the designated things, which are the action `flip` and the base types `Loc`, `Tid`,
`Lock`; and the axioms `EAx`, pairs of erased regions. -/
structure ESig where
  /-- the base types, the pure instructions and the actions, with their types -/
  sig : Sig
  /-- the designated things: `flip`, `Loc`, `Tid`, `Lock` -/
  des : sig.Des
  /-- the axioms: pairs of erased regions -/
  EAx : ∀ {Γ : Ctx sig} {L : sig.LTy},
    ETm sig des.tid des.lck Γ L .reg → ETm sig des.tid des.lck Γ L .reg → Prop

namespace ESig

/-- the action of choice, `flip : 1 → 1 + 1` -/
abbrev flip (E : ESig) : E.sig.Flip := E.des.flip

/-- the type of locations -/
abbrev loc (E : ESig) : E.sig.Base := E.des.loc

/-- the type of thread names -/
abbrev tid (E : ESig) : E.sig.Base := E.des.tid

/-- the type of lock names -/
abbrev lck (E : ESig) : E.sig.Base := E.des.lck

/-- The erased terms of an erased signature. -/
abbrev Tm (E : ESig) (Γ : Ctx E.sig) (L : E.sig.LTy) (P : E.sig.CTy) : Type :=
  ETm E.sig E.tid E.lck Γ L P

/-- **The equality of erased terms of an erased signature**, `Γ | k : l ⊢ₑ e = e'`. -/
abbrev Eqv (E : ESig) {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy} (e e' : E.Tm Γ L P) : Prop :=
  EEqv E.EAx e e'

/-- The erased signature over `S` with the designated things `D`, whose axioms are the four laws
of `flip`. -/
def ofDes (S : Sig) (D : S.Des) : ESig where
  sig := S
  des := D
  EAx := FlipAx D.flip D.tid D.lck

/-- The erased signature over `S` whose axioms are the four laws of `flip`. -/
def ofFlip (S : Sig) (flip : S.Flip) (loc tid lck : S.Base) : ESig :=
  ofDes S ⟨flip, loc, tid, lck⟩

/-- An erased signature has the laws of `flip` when each is one of its axioms. -/
def HasFlipAx (E : ESig) : Prop :=
  ∀ {Γ : Ctx E.sig} {L : E.sig.LTy} {e e' : E.Tm Γ L .reg}, FlipAx E.flip E.tid E.lck e e' → E.EAx e e'

theorem hasFlipAx_ofFlip (S : Sig) (flip : S.Flip) (loc tid lck : S.Base) :
    (ofFlip S flip loc tid lck).HasFlipAx := fun h => h

end ESig

end Structured

/-! ## Silmaril conversions for the existing erased signatures -/

abbrev ESig.des (E : ESig) : E.sig.Des := ⟨E.flip, E.loc, E.tid, E.lck⟩

abbrev ESig.structured (E : ESig) : Structured.ESig := ⟨E.sig, E.des, E.EAx⟩

abbrev Structured.ESig.flat (E : Structured.ESig) : SSA.ESig :=
  ⟨E.sig, E.flip, E.loc, E.tid, E.lck, E.EAx⟩

theorem ESig.flat_structured (E : ESig) : E.structured.flat = E := rfl

theorem Structured.ESig.structured_flat (E : Structured.ESig) : E.flat.structured = E := rfl

/-- The four choice laws at any designated signature. -/
abbrev ESig.ofDes (S : Sig) (D : S.Des) : ESig := (Structured.ESig.ofDes S D).flat

theorem ESig.ofDes_eq_ofFlip (S : Sig) (D : S.Des) :
    ofDes S D = ofFlip S D.flip D.loc D.tid D.lck := rfl

end SSA
