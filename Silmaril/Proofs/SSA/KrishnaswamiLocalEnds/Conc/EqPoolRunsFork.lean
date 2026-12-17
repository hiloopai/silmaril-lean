module

public import Silmaril.SSA.KrishnaswamiLocalEnds.Conc.EqPoolRunsFork.Defs
public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.EqPoolRunsFork.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Conc/EqPoolRunsFork.lean` at `f103e7f4d8610c940e6caaf04c34d377ca9d05e1`.
See the [local termination guide](../../../../../docs/ssa/ssa-v2/krishnaswami-local-ends.md).
-/

public section

namespace SSA.Vf103e7f4.Proofs

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open SSA.Vaa55df56.Ref (CTotEnds)
open Nom SepAlg
open scoped Pointwise ProdAlg

open SSA.Vf103e7f4.Ref (CTotEndsS)

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

-- Keep the source instance for the child’s unit result.
attribute [local instance high] SSA.Ref.instNominalPUnit in
theorem forkFirst_endsS (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} (hΦ : Φ.IsPure)
    (hent : P₀.Entails Φ)
    (hct : CTotEndsS c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {X : Type} [Nominal 𝔸 X] (hst : Pool.HasStart I.sig X T.sem D q.1) :
    ∀ pc pp : Part 𝔸 W T.Fml, pc ∈ T.sem (P.at γ) → Join pc pp q.1 →
      ∃ (lvl : T.Fml → ℕ) (Qc : PostT 𝔸 W T.Fml (I.lab (.arr .unit)))
        (Sc : PostP 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ),
        I.Mt.SafeDTotRev True T.sem lvl Qc Sc D (c.den γ) pc m O := fun pc pp hpc hj => by
  have hmem : ((pc, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈
      (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
    ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hpc, rfl⟩,
      join_comm (join_emp pc), Obs.join_none_right _⟩, hΦ γ q _ (hent γ hq)⟩
  have hpcD : supp pc ⊆ D := by
    refine subset_trans ?_ hqD
    rw [part_W1 hW1 pc pp q.1 hj]
    exact Finset.subset_union_left
  exact hct γ _ hmem D hD hpcD (Vf103e7f4.SC.Pool.HasStart.of_join hst hj).cast

theorem poolLawRuns_forkFirst_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ Φ : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    (d : CTm T Γ ξ (.arr A) .reg) (r : CTm T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : CTotEndsS c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hv : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ :=
  fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_forkFirst] at s1 ⊢
    rw [den_firstFork] at s2 ⊢
    by_cases hst : Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · exact SSA.SC.Pool.EquivR.fork_first_runs hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (CTm.den_childStops d γ)
        (CTm.den_local_reg hL hW1 c hc γ) (forkFirst_endsS hW1 P Q hΦ hent hct hq hD hqD hst)
        s1 s2
    · exact ⟨Pool.LeR.of_not_hasStart hst s1.sup s2.sup,
        Pool.LeR.of_not_hasStart hst s2.sup s1.sup⟩

theorem forkPast_endsS (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ}
    {A : S.Ty} (P : FmlIn T Γ) {d : CTm T Γ ξ (.arr A) .reg}
    (hdt : CTotEndsS d F)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) (hPr : Precise T.sem (P.at γ))
    {X : Type} [Nominal 𝔸 X] (hst : Pool.HasStart I.sig X T.sem D q.1) :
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
  exact hdt γ f hf D hD hfD (Vf103e7f4.SC.Pool.HasStart.of_join hst (join_comm hj.1)).cast

theorem poolLawRuns_forkPast_endsS (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
    (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) {d : CTm T Γ ξ (.arr A) .reg}
    (r : CTm T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : CTotEndsS d F)
    (hv : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D hD hqD => by
    have s1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
    have s2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
    rw [den_forkPast] at s1 ⊢
    rw [den_pastFork] at s2 ⊢
    by_cases hst : Pool.HasStart I.sig (I.lab l) T.sem D q.1
    · exact SSA.SC.Pool.EquivR.fork_past_runs hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
        (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb)
        (CTm.den_local_reg hL hW1 d hd γ)
        (forkPast_endsS hW1 P hdt hq hD hqD
          (V4b3f8f5b.Ref.precise_of_validRuns_fork hW1 hst s1) hst) s1 s2
    · exact ⟨Pool.LeR.of_not_hasStart hst s1.sup s2.sup,
        Pool.LeR.of_not_hasStart hst s2.sup s1.sup⟩

end Ref
end SSA.Vf103e7f4.Proofs
