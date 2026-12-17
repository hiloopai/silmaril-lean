module

public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.PoolLawGoals.Defs

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *SSA-v2*,
`lean/SSA/SC/Thread/PoolLawGoals.lean` at
`aa55df56b101537cecd84b3411535fad12ca07fb`.
See the [hereditary soundness guide](../../../../../docs/ssa/ssa-v2/krishnaswami-total-sound.md).
-/

public section

namespace SSA.Vaa55df56.Proofs

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

-- Match the nominal action on the unit return in the authored fork-first triple.
attribute [local instance high] SSA.Ref.instNominalPUnit

open SSA.Vaa55df56.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem forkFirst_ends (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {P₀ Φ : CAssn T Γ}
    (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} (hΦ : Φ.IsPure)
    (hent : P₀.Entails Φ)
    (hct : CTotEnds c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ P₀.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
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
  exact hct γ _ hmem D hD hpcD

theorem forkPast_ends (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S} {ξ : Comp Γ} {F : CAssn T Γ}
    {A : S.Ty} (P : FmlIn T Γ) {d : CTm T Γ ξ (.arr A) .reg}
    (hdt : CTotEnds d F)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ (P.assn.star F).sat γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) (hPr : Precise T.sem (P.at γ)) :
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
  exact hdt γ f hf D hD hfD

end Ref
end SSA.Vaa55df56.Proofs
