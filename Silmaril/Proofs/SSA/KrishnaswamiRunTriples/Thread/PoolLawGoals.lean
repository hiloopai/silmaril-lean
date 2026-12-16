module

public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawGoals.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_lock_full {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) {γ : I.env Γ} {q : LPart 𝔸 W T.Fml}
    (hq : q ∈ (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F).sat γ) :
    ∃ p₀ : Part 𝔸 W T.Fml,
      Join p₀ (cell W (T.lckN.nm (I.val v.lg γ)) (LCell.full false (R.at γ))) q.1 := by
  obtain ⟨x, f, ⟨o, lk, ho, hlk, hj₁⟩, -, hj⟩ := hq
  have hx : x.1 = cellAt 1 one_pos (le_refl 1) false v.lg R γ := by
    have h := hj₁.1
    rw [ho.1] at h
    exact (join_func h (join_comm (join_emp lk.1))).trans hlk.1
  have h := join_comm hj.1
  rw [hx] at h
  exact ⟨f.1, h⟩

theorem proof_den_forkFirst {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)).den γ =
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

theorem proof_forkFirst_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ} (P Q : FmlIn T Γ)
    {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ} (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg.reg .tot (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O := fun pc pp hpc hj => by
  have hmem : ((pc, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
    ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hpc, rfl⟩,
      join_comm (join_emp pc), Obs.join_none_right _⟩, hΦ γ q _ (hent γ hq)⟩
  have hpcD : supp pc ⊆ D := by
    refine subset_trans ?_ hqD
    rw [part_W1 hW1 pc pp q.1 hj]
    exact Finset.subset_union_left
  exact ⟨_, _, _, _, _, hct.1 γ _ hmem D hD hpcD Q.lv ∅ (Or.inr rfl)⟩

theorem proof_den_pastFork {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A : S.Ty} (P Q : FmlIn T Γ)
    (c : CTm T Γ ξ (.arr .unit) .reg) (d : CTm T Γ ξ (.arr A) .reg)
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg) (γ : I.env Γ) :
    (CTm.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d).den γ =
      Tree.bind (d.den γ) fun x =>
        Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
          (Pool.fpR (Tree.bind (c.den γ) fun _ => Tree.stopT)
            (fun a x => r.den ((γ, T.tidN.of a), x)) x) := by
  rw [den_seq]
  refine congrArg (Tree.bind (d.den γ)) (funext fun x => ?_)
  rw [CTm.den_fork, CTm.den_wk]
  refine congrArg (Tree.node _) (congr (congrArg Sum.elim (funext fun a => ?_)) rfl)
  erw [CTm.den_ren, Interpretation.renEnv_swap]

theorem proof_forkPast_tot (hW1 : NomSepAlg.W1 𝔸 W) {Es : EffSem I} {𝓔 : CEffAlg T}
    {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ} {A : S.Ty} (P : FmlIn T Γ)
    {d : CTm T Γ ξ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
    (hdt : (CJudg.reg .tot Ld d F εd).Valid Es)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D)
    (hPr : ∀ (p pc pc' : Part 𝔸 W T.Fml), pc ∈ T.sem (P.at γ) → pc' ∈ T.sem (P.at γ) →
      (∃ f, Join f pc p) → (∃ f, Join f pc' p) → pc = pc') :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qd : PostT 𝔸 W T.Fml (I.lab (.arr A)))
        (Sd : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qd Sd D (d.den γ) pp m O := fun pc pp hpc hjp => by
  obtain ⟨h, f, hh, hf, hj⟩ := hq
  obtain rfl : pc = h.1 :=
    hPr q.1 pc h.1 hpc hh.1 ⟨pp, join_comm hjp⟩ ⟨f.1, join_comm hj.1⟩
  obtain rfl : pp = f.1 := join_cancel (join_comm hjp) (join_comm hj.1)
  have hfD : supp f.1 ⊆ D := by
    refine subset_trans ?_ hqD
    rw [part_W1 hW1 h.1 f.1 q.1 hj.1]
    exact Finset.subset_union_right
  obtain ⟨m, O, hmO⟩ : ∃ m O, f.2.Allows m O := by
    cases hf2 : f.2 with
    | none => exact ⟨⊤, ∅, Or.inl rfl⟩
    | obs m O => exact ⟨m, O, Or.inr rfl⟩
  exact ⟨_, _, _, _, _, hdt.1 γ f hf D hD hfD m O hmO⟩

end Ref

end SSA.Designated
