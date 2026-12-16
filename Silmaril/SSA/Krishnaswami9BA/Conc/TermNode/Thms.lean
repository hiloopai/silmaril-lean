module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/TermNode.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The trees of the thread formers (notes/concurrent/model.md 5.3)

The denotation of a former with a thread node is that node, with the denotations of its subterms
after it.  Nothing here is about safety.

* `Tree.stopT_eq`, `Tree.supports_stopT`: the tree that stops its thread.
* `val_var_z`; `NameTy.supp_of`: the names of the element of a name.
* `CTm.den_fork`, `den_join`, `den_detach`, `den_newlock`, `den_acquire`, `den_release`,
  `den_destroy`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

namespace CTm9BA

variable {l : S.LTy}

theorem den_fork (P Q : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg)
    (r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm9BA.fork P Q c r).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Sum.elim (fun a => r.den (γ, T.tidN.of a))
          fun _ => Tree.bind (c.den γ) fun _ => Tree.stopT) := by
  simp only [CTm9BA.den]
  refine (Tree.thrOp_bind _ _ _).trans (congrArg _ (funext fun b => ?_))
  cases b <;> rfl

theorem den_join (v : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.join v r).den γ =
      Tree.node (⟨.inr .join, T.tidN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_detach (v : Tm S .pure ξ.ctx (.base T.tid)) (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.detach v r).den γ =
      Tree.node (⟨.inr .detach, T.tidN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_newlock (R : FmlInD16 T Γ) (r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm9BA.newlock R r).den γ =
      Tree.node (⟨.inr .newlock, R.at γ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun ℓ => r.den (γ, T.lckN.of ℓ) :=
  Tree.thrOp_bind _ _ _

theorem den_acquire (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.acquire v r).den γ =
      Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_release (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.release v r).den γ =
      Tree.node (⟨.inr .release, T.lckN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

theorem den_destroy (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm9BA.destroy v r).den γ =
      Tree.node (⟨.inr .destroy, T.lckN.nm (I.val v.lg γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  Tree.thrOp_bind _ _ _

end CTm9BA

end Ref

end SSA
