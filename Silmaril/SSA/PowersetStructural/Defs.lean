module

public import Silmaril.SSA.PowersetFrame.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

/-! # Structural rules for Neel Krishnaswami’s historical powerset calculus

New Silmaril definitions for *ssa-v2*, `notes/lab-assertions-powerset.md`
§§4.7 and 7.1, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`. The finite judgements are unchanged.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetStructural

open _root_.SSA AssertionPowerset PowersetC1.Finite

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type u}
    {Γ Δ : Ctx S} {P : S.CTy}

/-- Reindex the data environment in an entry or exit refinement.
Logical parameters, control arguments and heaps do not change. -/
noncomputable def pull (σ : Subst Γ Δ) (U : Pred C I Γ P) : Pred C I Δ P :=
  fun i δ => U i (C.interp.subst σ δ)

/-- Closure of the signature leaves, including the stoup refinement.
The judgement and its structural rules are not part of this hypothesis. -/
def SubstClosed (C : Spec H S) (Ax : Leaves.{u} C) : Prop :=
  ∀ {I Γ Δ L} (σ : Subst Γ Δ) (r s : Reg S Γ L) (U : Pred C I Γ .reg) Q,
    Ax r s U Q → Ax (r.subst σ) (s.subst σ) (pull σ U) (pull σ Q)

/-- The printed §4.7 signature rule. Choose one declared axiom and one
pure substitution for the entire leaf, independently of the input.
Both endpoint typings are still required by `Proof.given`. -/
inductive Instances (C : Spec H S) (Ax : Leaves.{u} C) : Leaves.{u} C
  | atSubst {I Γ Δ L} {r s : Reg S Γ L} {U : Pred C I Γ .reg} {Q : Pred C I Γ (.lab L)}
      (σ : Subst Γ Δ) : Ax r s U Q → Instances C Ax (r.subst σ) (s.subst σ) (pull σ U) (pull σ Q)

end Silmaril.SSA.PowersetStructural
