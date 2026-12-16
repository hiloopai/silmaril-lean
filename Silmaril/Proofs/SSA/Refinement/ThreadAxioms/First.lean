module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
import Silmaril.SSA.Refinement.Reorder.First.Thms
import Silmaril.SSA.KrishnaswamiSyntax.Conc.Local.Thms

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

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (act : ∀ a, I.mach.LocalAct a)
  {Es : EffSem I} {𝓔 : CEffAlg T}

include he hi hw act

theorem forkFirst {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es) :
    OnDomain (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.fork P Q c
      (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.ffK (fun e : PEmpty => e.elim) (c.den γ) (d.den γ) fun x => r.den (γ, x)) := by
    rw [CTm.den_fork]
    refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_))
      (funext fun _ => congrArg (Tree.bind (c.den γ))
        (funext fun _ => Tree.thrOp_bind _ _ _)))
    rw [den_seq, CTm.den_wk]
    refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
    erw [CTm.den_join, CTm.den_ren, Interpretation.renEnv_lift, Interpretation.renEnv_wk]
    have hx : I.val (Tm.lg (c := (ξ.c (A := .base T.tid)).c (A := A)) (.var (.s .z)))
        (((γ, T.tidN.of a), x) : I.env (A :: .base T.tid :: Γ)) = T.tidN.of a := by
      simp only [Tm.lg, Tm.ren, Interpretation.val]
      rfl
    rw [hx, T.tidN.nm_of]
  have e2 : (CTm.slet (.lam (CTm.wk (.slet (.lam r) d))) c).den γ =
      Tree.bind (c.den γ) fun _ => Tree.bind (d.den γ) fun x => r.den (γ, x) := by
    rw [den_seq]
    refine congrArg (Tree.bind (c.den γ)) (funext fun u => ?_)
    rw [CTm.den_wk, den_seq]
  rw [e1] at s1 ⊢
  rw [e2] at s2 ⊢
  have htot : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O := fun pc pp hpc hj => by
    have hmem : ((pc, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
        (((obsA T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
      ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hpc, rfl⟩,
        join_comm (join_emp pc), Obs.join_none_right _⟩, hΦ γ q _ (hent γ hq)⟩
    have hpcD : supp pc ⊆ D := by
      refine subset_trans ?_ hqD
      rw [part_W1 hw pc pp q.1 hj]
      exact Finset.subset_union_left
    exact ⟨_, _, _, _, _, hct.1 γ _ hmem D hD hpcD Q.lv ∅ (Or.inr rfl)⟩
  exact Refinement.Reorder.fork_first hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct act hw) T.sem_smul (CTm.den_childStops d γ)
    (CTm.den_local_reg act hw c hc γ) htot s1 s2

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
