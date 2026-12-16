module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
import Silmaril.SSA.Refinement.Reorder.Past.Thms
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

theorem forkPast {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg.reg .tot Ld d F εd).Valid Es) :
    OnDomain (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) := by
  intro γ q hq D hD hqD s1 s2
  have e1 : (CTm.fork P Q c (.slet (.lam r) d.wk)).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Pool.fpK (Tree.bind (c.den γ) fun _ => Tree.stopT) (d.den γ)
          fun a x => r.den ((γ, T.tidN.of a), x)) := by
    rw [CTm.den_fork]
    refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
    rw [den_seq, CTm.den_wk]
  have e2 : (CTm.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d).den γ =
      Tree.bind (d.den γ) fun x =>
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fpR (Tree.bind (c.den γ) fun _ => Tree.stopT)
            (fun a x => r.den ((γ, T.tidN.of a), x)) x) := by
    rw [den_seq]
    refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
    rw [CTm.den_fork, CTm.den_wk]
    refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
    rw [CTm.den_ren, Interpretation.renEnv_swap]
  rw [e1] at s1 ⊢
  rw [e2] at s2 ⊢
  obtain ⟨h, f, hh, hf, hj⟩ := hq
  -- At every actual comparison start the fork must pass its
  -- permission check, which includes precision. No global precision
  -- assumption is needed for parts that admit no such start.
  by_cases hPr : Precise T.sem (P.at γ)
  swap
  · have impossible : ∀ (E : Pool.Env 𝔸 W T.Fml (I.lab l)) [MulAction (FinPerm 𝔸) E.Q] K x t B o,
        D ⊆ K → Pool.Start E K B t q.1 o x → Pool.StopOk T.sem (fun _ => ∅) o →
        Pool.Fits T.sem (Pool.Cfg.one B t
          (Tree.node ⟨.inr .fork, (P.at γ, Q.at γ)⟩
            (Pool.fpK (Tree.bind (c.den γ) fun _ => Tree.stopT) (d.den γ)
              fun a z => r.den ((γ, T.tidN.of a), z))) q.1 o) (E.part x) → False := by
      intro E _ K x t B o sub start stop fit
      exact s1.free E K x t B o sub start stop fit _ (.refl _)
        ⟨t, _, _, FMap.val_single_self _ _, _, _, rfl, fun ok => hPr ok.1⟩
    exact ⟨⟨s1, s2, fun E _ K x t B o sub start stop fit =>
        (impossible E K x t B o sub start stop fit).elim⟩,
      ⟨s2, s1, fun E _ K x t B o sub start stop fit =>
        (impossible E K x t B o sub start stop (Pool.fits_one_iff.mp fit)).elim⟩⟩
  have htot : ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O := fun pc pp hpc hjp => by
    obtain rfl : pc = h.1 :=
      hPr q.1 pc h.1 hpc hh.1 ⟨pp, join_comm hjp⟩ ⟨f.1, join_comm hj.1⟩
    obtain rfl : pp = f.1 := join_cancel (join_comm hjp) (join_comm hj.1)
    have hfD : supp f.1 ⊆ D := by
      refine subset_trans ?_ hqD
      rw [part_W1 hw h.1 f.1 q.1 hj.1]
      exact Finset.subset_union_right
    obtain ⟨m, O, hmO⟩ : ∃ m O, f.2.Allows m O := by
      cases hf2 : f.2 with
      | none => exact ⟨⊤, ∅, Or.inl rfl⟩
      | obs m O => exact ⟨m, O, Or.inr rfl⟩
    exact ⟨_, _, _, _, _, hdt.1 γ f hf D hD hfD m O hmO⟩
  exact Refinement.Reorder.fork_past hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct act hw) T.sem_smul (CTm.den_local_reg act hw d hd γ) htot
    s1 s2

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
