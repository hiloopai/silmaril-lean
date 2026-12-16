module

public import Silmaril.SSA.Krishnaswami.Conc.Mach.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesStep.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EffGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffGen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The steps of the generators in the machine of threads (notes/concurrent/proofs-laws.md, L3 (a))

What each generator of the model does from a part of its precondition, in every frame.  These
are the hypotheses of the laws of the predicates on segments for one node.

* `act_step`: an action with a specification has an outcome.  `act_step_det`: a deterministic one
  has one outcome.  `act_step_ro`: a read-only one returns one value and leaves the state, the same
  value in every frame, since the actions are local.
* `exhale_step`: `exhale` of a determinate family, from a part of the family, gives the part up.
* `observe_step`: `observe` of a functional family, from a part of the family, leaves the state.
* `new_step`: `new` makes a name that the state does not have.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The step of an action in the machine of threads is its step in the model. -/
theorem mt_step_act (f : S.EOp) (a : I.ty (S.esrc f)) (w : W) :
    I.Mt.step ⟨.inl f, a⟩ w = I.mach.step ⟨f, a⟩ w :=
  proof_mt_step_act f a w

section Act

variable {f : S.EOp} (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) {a : I.ty (S.esrc f)}
  {b : I.ty sp.G} {h : W} (hh : h ∈ sp.pre a b)

include hsp hh

/-- An action with a specification has an outcome, in every frame. -/
theorem act_step {g w : W} (hj : Join h g w) :
    ∃ O, I.Mt.step ⟨.inl f, a⟩ w = some O ∧ O ≠ ∅ := by
  obtain ⟨O, hstep, hne, -⟩ := hsp a b h hh g w hj
  exact ⟨O, (mt_step_act f a w).trans hstep, hne⟩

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

/-- `exhale` of a determinate family, from a part of the family: the part is given up. -/
theorem exhale_step (hd : 𝓟.Determinate) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.exhale A), 𝓟⟩ w = some {Res.mk ∅ (e, g)} :=
  proof_exhale_step hW1 hd hp hj

/-- `observe` of a functional family, from a part of the family: the state is left. -/
theorem observe_step (hd : 𝓟.Functional) (hp : h ∈ 𝓟.sat e) (hj : Join h g w) :
    I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} :=
  proof_observe_step hW1 hd hp hj

omit hW1 in
/-- `new` makes a name that the state does not have. -/
theorem new_step {l : 𝔸} (hl : l ∉ supp w) :
    I.Mt.step ⟨.inr .new, PUnit.unit⟩ w = some {Res.mk {l} (l, w)} :=
  proof_new_step hl

end Ghost

end Ref

end SSA
