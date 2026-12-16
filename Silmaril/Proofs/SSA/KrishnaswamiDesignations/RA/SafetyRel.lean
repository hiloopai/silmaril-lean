module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyRel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRel.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]

variable {R : RAV.Over I.Mt Mem} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem proof_raPart_ret : (raPart R T).Ret := fun {_ Post D e ρ} he hK hρ => by
  obtain ⟨O, hO⟩ := ρ.2.2.exists_set
  refine RAV.rSafeD_ret_iff.2 ⟨supports_ret_of he, hK.2.1, ⟨O, ?_⟩, hK.1⟩
  show ((R.eraseP ρ.2.1, ρ.2.2.set O) : LPart 𝔸 W T.Fml) ∈ Post e
  rw [hO]
  exact hρ

theorem proof_raPart_frame : (raPart R T).Frame := fun {_ Post A F D c ρ} h hρ hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hρ
  obtain ⟨r₁, r₂, hjr, e1, e2⟩ := R.eraseP_split hj.1
  have hc := (R.cur_join hjr.1).1 hK.1
  have hr₁ : supp (𝔸 := 𝔸) r₁ ⊆ D := by
    refine Finset.Subset.trans ?_ hK.2.2
    rw [part_W1 R.w1 _ _ _ hjr]
    exact Finset.subset_union_left
  have hs : RSafeP R Post D V c (r₁, q₁.2) :=
    h (V, (r₁, q₁.2)) (by
      show ((R.eraseP r₁, q₁.2) : LPart 𝔸 W T.Fml) ∈ A
      rw [e1]
      exact hq₁) ⟨hc.1, hK.2.1, hr₁⟩
  have h2 := RAV.RSafeD.frame_sem R.viewGrows
    (F := fun V => {r : Part 𝔸 Mem T.Fml | R.eraseP r = f.1 ∧ R.Cur V r.1})
    (fun _ _ hV _ hr => ⟨hr.1, R.cur_mono hr.2 hV⟩) hs hjr ⟨e2, hc.2⟩
  refine RAV.RSafeD.conseq h2 (fun _ y hy => ?_) (fun _ y hy => ?_)
  · obtain ⟨p', f', hj', ⟨⟨O, hO⟩, hcur⟩, ef, hcf⟩ := hy
    have hje : Join (R.eraseP p') f.1 (R.eraseP y.2.2) := ef ▸ R.eraseP_join hj'
    refine ⟨?_, (R.cur_join hj'.1).2 ⟨hcur, hcf⟩⟩
    show ∃ O', _ ∈ SepAlg.star (Post y.1) F
    have hjo : Join q₁.2 f.2 q.2 := hj.2
    rcases Obs.join_iff.1 hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨O', hO'⟩ := f.2.exists_set
      refine ⟨O', (R.eraseP p', q₁.2.set O), f, hO, hf, hje, ?_⟩
      show Join (q₁.2.set O) f.2 (q.2.set O')
      rw [h1, h2, hO']
      exact Obs.join_none_left _
    · refine ⟨O, (R.eraseP p', q₁.2.set O), f, hO, hf, hje, ?_⟩
      show Join (q₁.2.set O) f.2 (q.2.set O)
      rw [h1, h2]
      exact Obs.join_none_right _
  · obtain ⟨p', f', -, hp, -⟩ := hy
    exact hp.1.elim

end Ref

end SSA.Designated
