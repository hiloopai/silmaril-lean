module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/EffGen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA.Ref.Graded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **The effect algebra is right about the actions of the model** ((I6) and (I7), for the
actions that the algebra names): an action with the predicate `ro` is read-only in the machine,
and one with the predicate `det` is deterministic. -/
structure CEffAlg.ActValid {T : ThrModelD16 I} (𝓔 : CEffAlg T) : Prop where
  ro_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .ro (𝓔.act f v) →
    I.ReadOnly f
  det_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .det (𝓔.act f v) →
    I.Deterministic f

end SSA.Ref.Graded

/-! ## Silmaril conversions to and from the bundled algebra -/

namespace SSA.Ref
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- Project the effect algebra out of the earlier record. -/
def CEffAlg9BA.graded (e : CEffAlg9BA T) : Graded.CEffAlg T where
  __ := e

theorem CEffAlg9BA.graded_valid (e : CEffAlg9BA T) : e.graded.ActValid :=
  ⟨e.ro_act, e.det_act⟩

/-- Restore the two fields required by the earlier calculus. -/
def Graded.CEffAlg.bundle (e : Graded.CEffAlg T) (h : e.ActValid) : CEffAlg9BA T where
  __ := e
  ro_act := h.ro_act
  det_act := h.det_act

theorem Graded.CEffAlg.graded_bundle (e : Graded.CEffAlg T) (h : e.ActValid) :
    (e.bundle h).graded = e := rfl

theorem CEffAlg9BA.bundle_graded (e : CEffAlg9BA T) :
    e.graded.bundle e.graded_valid = e := rfl

/-- Exactly the algebras satisfying action validity occur in the earlier record. -/
theorem Graded.CEffAlg.exists_bundle_iff (e : Graded.CEffAlg T) :
    (∃ b : CEffAlg9BA T, b.graded = e) ↔ e.ActValid :=
  ⟨fun ⟨b, he⟩ => he ▸ b.graded_valid, fun h => ⟨e.bundle h, rfl⟩⟩

end SSA.Ref
