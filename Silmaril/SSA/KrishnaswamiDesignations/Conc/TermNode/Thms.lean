module

public import Silmaril.SSA.KrishnaswamiBridge.Conc.TermNode.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.TermNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/TermNode.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

/-- The newest variable, at an environment. -/
theorem val_var_z {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.val (.var .z) ((γ, a) : I.env (A :: Γ)) = a := by
  simp only [Interpretation.val, Interpretation.var]

/-- The names of the element of a name are that name. -/
theorem NameTy.supp_of {J : Interpretation 𝔸 𝒟 W} {b : S.Base} (N : NameTy J b) (a : 𝔸) :
    supp (𝔸 := 𝔸) (N.of a) ⊆ {a} :=
  NameTy.proof_supp_of N a

namespace CTm

variable {l : S.LTy}

theorem den_fork (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.fork P Q c r).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Sum.elim (fun a => r.den (γ, T.tidN.of a))
          fun _ => Tree.bind (c.den γ) fun _ => Tree.stopT) := by
  simp only [CTm.den]
  refine (Tree.thrOp_bind _ _ _).trans (congrArg _ (funext fun b => ?_))
  cases b <;> rfl

theorem den_join (v : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.join v r).den γ =
      Tree.node (⟨.inr .join, T.tidN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_detach (v : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.detach v r).den γ =
      Tree.node (⟨.inr .detach, T.tidN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_newlock (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.newlock R r).den γ =
      Tree.node (⟨.inr .newlock, R.at γ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun ℓ => r.den (γ, T.lckN.of ℓ) :=
  Tree.thrOp_bind _ _ _

theorem den_acquire (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.acquire v r).den γ =
      Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_release (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.release v r).den γ =
      Tree.node (⟨.inr .release, T.lckN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_destroy (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.destroy v r).den γ =
      Tree.node (⟨.inr .destroy, T.lckN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

end CTm

end Ref

end SSA.Designated
