module

public import Silmaril.SSA.Krishnaswami.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesStep.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EffGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffGen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The step of an action in the machine of threads is its step in the model. -/
theorem mt_step_actD16 (f : S.EOp) (a : I.ty (S.esrc f)) (w : W) :
    I.Mt.step ⟨.inl f, a⟩ w = I.mach.step ⟨f, a⟩ w :=
  proof_mt_step_actD16 f a w

section Act

variable {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) {a : I.ty (S.esrc f)}
  {b : I.ty sp.G} {h : W} (hh : h ∈ sp.pre a b)

include hsp hh

/-- An action with a specification has an outcome, in every frame. -/
theorem act_stepD16 {g w : W} (hj : Join h g w) :
    ∃ O, I.Mt.step ⟨.inl f, a⟩ w = some O ∧ O ≠ ∅ := by
  obtain ⟨O, hstep, hne, -⟩ := hsp a b h hh g w hj
  exact ⟨O, (mt_step_actD16 f a w).trans hstep, hne⟩

/-- A deterministic action has one outcome, in every frame. -/
theorem act_step_detD16 (hdet : I.Deterministic f) {g w : W} (hj : Join h g w) :
    ∃ o, I.Mt.step ⟨.inl f, a⟩ w = some {o} :=
  proof_act_step_detD16 sp hsp hh hdet hj

/-- A read-only action returns one value and leaves the state; the value is the same in every
frame, since the action is local. -/
theorem act_step_roD16 (hL : ∀ a, I.mach.LocalAct a) (hro : I.ReadOnly f) :
    ∃ x : I.ty (S.etrg f), ∀ g w, Join h g w →
      I.Mt.step ⟨.inl f, a⟩ w = some {Res.mk ∅ (x, w)} :=
  proof_act_step_roD16 sp hsp hh hL hro

end Act

section Ghost

variable (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {e : I.ty A} {h g w : W}

include hW1

/-- `observe` of a functional family, from a part of the family: the state is left. -/
theorem observe_stepD16 (hd : 𝓟.Functional) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} :=
  proof_observe_stepD16 hW1 hd hp hj

end Ghost

end Ref

end SSA
