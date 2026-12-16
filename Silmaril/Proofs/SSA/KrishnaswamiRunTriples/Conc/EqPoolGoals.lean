module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolGoals.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

public section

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

theorem proof_den_forkJoin (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) :
    (CTm.fork P Q c (.join (.var .z) r.wk)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => joinT T a (r.den γ) := by
  rw [CTm.den_fork]
  congr 1
  congr 1
  funext a
  rw [CTm.den_join, Interpretation.val_lg_z, T.tidN.nm_of, CTm.den_wk]

theorem proof_den_seq_wk {A : S.Ty} (c : CTm T Γ ξ (.arr A) .reg) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (r.wk (A := A))) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
  rw [den_seq]
  congr 1
  funext a
  rw [CTm.den_wk]

theorem proof_den_forkFork (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
      forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
        forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) := by
  rw [CTm.den_fork]
  congr 1
  congr 1
  funext a
  rw [CTm.den_fork, CTm.den_wk]
  rfl

theorem proof_den_forkFork_swap (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))).den γ =
      forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
        forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) := by
  rw [CTm.den_fork]
  congr 1
  congr 1
  funext b
  rw [CTm.den_fork, CTm.den_wk]
  show forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) _ = _
  congr 1
  funext a
  erw [CTm.den_ren, Interpretation.renEnv_swap]

theorem proof_den_forkDetach (v : Tm S .pure ξ.ctx (.base T.tid)) (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T (.base T.tid :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.fork P Q c (.detach v.wk r)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun b =>
        detachT T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.tidN.of b)) := by
  rw [CTm.den_fork]
  congr 1
  congr 1
  funext b
  rw [CTm.den_detach, Interpretation.val_lg_wk]

theorem proof_den_newlockDetach (v : Tm S .pure ξ.ctx (.base T.tid)) (R : FmlIn T Γ)
    (r : CTm T (.base T.lck :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.newlock R (.detach v.wk r)).den γ =
      newlockT T (R.at γ) fun ℓ =>
        detachT T (T.tidN.nm (I.val v.lg γ)) (r.den (γ, T.lckN.of ℓ)) := by
  rw [CTm.den_newlock]
  congr 1
  funext ℓ
  rw [CTm.den_detach, Interpretation.val_lg_wk]

theorem proof_den_newlockDestroy (R : FmlIn T Γ) (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    (CTm.newlock R (.destroy (.var .z) r.wk)).den γ =
      newlockT T (R.at γ) fun ℓ => destroyT T ℓ (r.den γ) := by
  rw [CTm.den_newlock]
  congr 1
  funext ℓ
  have hn : T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))) = ℓ := by
    rw [val_var_z]
    exact T.lckN.nm_of ℓ
  rw [CTm.den_destroy, CTm.den_wk]
  show destroyT T (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))))
    (r.den γ) = _
  rw [hn]

end Ref

end SSA.Designated
