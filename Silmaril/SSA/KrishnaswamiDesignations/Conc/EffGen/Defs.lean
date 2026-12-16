module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/EffGen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- The step of an action in the machine of threads is its step in the model. -/
theorem mt_step_act (f : S.EOp) (a : I.ty (S.esrc f)) (w : W) :
    I.Mt.step ⟨.inl f, a⟩ w = I.mach.step ⟨f, a⟩ w :=
  Machine.only_step_of (M := I.M) (a := ⟨.inl f, a⟩) trivial w

section Act

variable {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr)
    {a : I.ty (S.esrc f)}
  {b : I.ty sp.G} {h : W} (hh : h ∈ sp.pre a b)

include hsp hh

/-- An action with a specification has an outcome, in every frame. -/
theorem act_step {g w : W} (hj : Join h g w) :
    ∃ O, I.Mt.step ⟨.inl f, a⟩ w = some O ∧ O ≠ ∅ := by
  obtain ⟨O, hstep, hne, -⟩ := hsp a b h hh g w hj
  exact ⟨O, (mt_step_act f a w).trans hstep, hne⟩

end Act

/-- **The effect algebra is right about the actions of the model** ((I6) and (I7), for the
actions that the algebra names): an action with the predicate `ro` is read-only in the machine,
and one with the predicate `det` is deterministic. -/
structure CEffAlg.ActValid {T : ThrModel I.toInterpretation 𝒩} (𝓔 : CEffAlg T) : Prop where
  ro_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .ro (𝓔.act f v) →
    I.ReadOnly f
  det_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .det (𝓔.act f v) →
    I.Deterministic f

end Ref

end SSA.Designated
