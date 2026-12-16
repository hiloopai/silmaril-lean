module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
import Silmaril.SSA.Refinement.Reorder.ForkPair.Thms
import Silmaril.SSA.Refinement.Reorder.ImmediateJoin.Thms

/-! Adapted from Neel Krishnaswami’s `EqPoolGoals` and `PoolLawGoals` at `146c6de8`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open SC Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref.ThreadAxioms

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

namespace Proofs

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W)

include he hw

theorem forkFork {P₀ : CAssn T Γ}
    (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ ξ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) ξ.c.c l .reg) :
    OnDomain (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))) P₀ := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
      forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
        forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext a
    rw [CTm.den_fork, CTm.den_wk]
    rfl
  have e2 : (CTm.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren MRen.swap9BA))).den γ =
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
    rw [CTm.den_ren, Interpretation.renEnv_swap]
  rw [e1] at s1 ⊢
  rw [e2] at s2 ⊢
  exact Refinement.Reorder.fork_fork hw (Model.mt_equivariant he) T.sem_smul s1 s2

theorem forkJoin {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg) :
    OnDomain (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.fork P Q c (.join (.var .z) r.wk)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => joinT T a (r.den γ) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext a
    rw [CTm.den_join, Interpretation.val_lg_z, T.tidN.nm_of, CTm.den_wk]
  have e2 : (CTm.slet (.lam (r.wk (A := .unit))) c).den γ =
      Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seq]
    congr 1
    funext a
    rw [CTm.den_wk]
  rw [e1] at s1 ⊢
  rw [e2] at s2 ⊢
  have key : forkT T (P.at γ) (Q.at γ) (c.den γ) (fun a => joinT T a (r.den γ)) =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.fjK (fun e : PEmpty => e.elim) (c.den γ) (r.den γ)) :=
    congrArg (Tree.node _) (congrArg (Sum.elim _) (funext fun _ =>
      congrArg (Tree.bind (c.den γ)) (funext fun _ => Tree.thrOp_bind _ _ _)))
  rw [key] at s1 ⊢
  exact Refinement.Reorder.fork_join hw (Model.mt_equivariant he) T.sem_smul (CTm.den_childStops c γ) s1 s2

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
