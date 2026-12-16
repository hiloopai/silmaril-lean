module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EffGen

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

section Act

variable {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr)
    {a : I.ty (S.esrc f)}
  {b : I.ty sp.G} {h : W} (hh : h ∈ sp.pre a b)

include hsp hh

/-- A deterministic action has one outcome, in every frame. -/
theorem act_step_det (hdet : I.Deterministic f) {g w : W} (hj : Join h g w) :
    ∃ o, I.Mt.step ⟨.inl f, a⟩ w = some {o} :=
  proof_act_step_det sp hsp hh hdet hj

/-- A read-only action returns one value and leaves the state; the value is the same in every
frame, since the action is local. -/
theorem act_step_ro (hL : ∀ a, I.mach.LocalAct a) (hro : I.ReadOnly f) :
    ∃ x : I.ty (S.etrg f), ∀ g w, Join h g w →
      I.Mt.step ⟨.inl f, a⟩ w = some {Res.mk ∅ (x, w)} :=
  proof_act_step_ro sp hsp hh hL hro

end Act

section Ghost

variable (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {e : I.ty A} {h g w : W}

include hW1

/-- `observe` of a functional family, from a part of the family: the state is left. -/
theorem observe_step (hd : 𝓟.Functional) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} :=
  proof_observe_step hW1 hd hp hj

end Ghost

end Ref

end SSA.Designated
