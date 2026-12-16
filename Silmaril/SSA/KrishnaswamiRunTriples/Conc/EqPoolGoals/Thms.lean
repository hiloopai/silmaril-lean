module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolGoals.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunTriples.Conc.EqPoolGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-! ## The trees of the two sides of a law of threads and locks -/

/-- The tree of `let a = fork[P, Q] c; join a; r`. -/
theorem den_forkJoin (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) :
    (CTm.fork P Q c (.join (.var .z) r.wk)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => joinT T a (r.den γ) :=
  proof_den_forkJoin P Q c r γ

/-- The tree of `c ; r`, for an `r` that does not use the result. -/
theorem den_seq_wk {A : S.Ty} (c : CTm T Γ ξ (.arr A) .reg) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (r.wk (A := A))) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ :=
  proof_den_seq_wk c r γ

/-- The tree of `let a = fork c₁; let b = fork c₂; r`. -/
theorem den_forkFork (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
      forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
        forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) :=
  proof_den_forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r γ

/-- The tree of `let b = fork c₂; let a = fork c₁; r`, with the two ids swapped in `r`. -/
theorem den_forkFork_swap (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))).den γ =
      forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
        forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) :=
  proof_den_forkFork_swap P₁ Q₁ P₂ Q₂ c₁ c₂ r γ

/-- The tree of `detach v; let b = fork c; r`. -/
theorem den_detachFork (v : Tm S .pure ξ.ctx (.base T.tid)) (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T (.base T.tid :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.detach v (.fork P Q c r)).den γ =
      detachT T (T.tidN.nm (I.val v.lg γ))
        (forkT T (P.at γ) (Q.at γ) (c.den γ) fun b => r.den (γ, T.tidN.of b)) := by
  rw [CTm.den_detach, CTm.den_fork]

/-- The tree of `let b = fork c; detach v; r`. -/
theorem den_forkDetach (v : Tm S .pure ξ.ctx (.base T.tid)) (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T (.base T.tid :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.fork P Q c (.detach v.wk r)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun b =>
        detachT T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.tidN.of b)) :=
  proof_den_forkDetach v P Q c r γ

/-- The tree of `detach v; let ℓ = newlock[R]; r`. -/
theorem den_detachNewlock (v : Tm S .pure ξ.ctx (.base T.tid)) (R : FmlIn T Γ)
    (r : CTm T (.base T.lck :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.detach v (.newlock R r)).den γ =
      detachT T (T.tidN.nm (I.val v.lg γ))
        (newlockT T (R.at γ) fun ℓ => r.den (γ, T.lckN.of ℓ)) := by
  rw [CTm.den_detach, CTm.den_newlock]
  rfl

/-- The tree of `let ℓ = newlock[R]; detach v; r`. -/
theorem den_newlockDetach (v : Tm S .pure ξ.ctx (.base T.tid)) (R : FmlIn T Γ)
    (r : CTm T (.base T.lck :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.newlock R (.detach v.wk r)).den γ =
      newlockT T (R.at γ) fun ℓ =>
        detachT T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.lckN.of ℓ)) :=
  proof_den_newlockDetach v R r γ

/-- The tree of `let ℓ = newlock[R]; destroy ℓ; r`. -/
theorem den_newlockDestroy (R : FmlIn T Γ) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.newlock R (.destroy (.var .z) r.wk)).den γ =
      newlockT T (R.at γ) fun ℓ => destroyT T ℓ (r.den γ) :=
  proof_den_newlockDestroy R r γ

end Ref

end SSA.Designated
