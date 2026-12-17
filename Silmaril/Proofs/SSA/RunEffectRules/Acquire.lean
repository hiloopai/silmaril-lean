module

public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms

/-! Neel Krishnaswami, *ssa-v2*, invariant safety §7.12(4) at
`26b65f27bbb41acd9277548fd81c824699bcaaa2`. Silmaril proof
adapting the frame split in `RunEffects.Reg.acquire`, itself
based on his `scRuns_acquire`. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {F : CAssn T Γ}
  {R : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)} {m : WithTop ℕ} {O : Finset ℕ}

/-- A whole unheld lock propagates the nonblocking tag.
The continuation need only meet the effect clause. -/
theorem Proofs.acquire1 (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) {δ : Fx}
    (cont : CEffRegR L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA 1 one_pos (le_refl 1) v.lg R)).star F) δ) :
    CEffRegR L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA 1 one_pos (le_refl 1) v.lg R)).star F) (Fx.nbOnly.both δ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨gen, tag⟩ := Fx.has_both.mp hπ
    obtain rfl := Fx.eq_nb_of_nbOnly gen
    have sup := supports_mono hD ((CTm.acquire v r).supports_den γ)
    rw [CTm.den_acquire] at sup ⊢
    obtain ⟨a, f, ⟨_, _, ⟨e₁, e₂⟩, ⟨c₁, c₂, prec⟩, ha⟩, hf, hj⟩ := hq
    let ℓ := T.lckN.nm (I.val v.lg γ)
    let cl := LCell.full false (R.at γ)
    have ec : a.1 = cell W ℓ cl := by
      have eq := ha.1
      rw [e₁, c₁] at eq
      exact join_func eq (join_comm (join_emp _))
    have eo : a.2 = Obs.obs m O := by
      have eq := ha.2
      rw [e₂, c₂] at eq
      exact join_func eq (Obs.join_none_right _)
    have tok : f.2 = Obs.none := by
      have eq := hj.2
      rw [eo] at eq
      rcases Obs.join_iff.mp eq with ⟨bad, _⟩ | ⟨empty, _⟩
      · cases bad
      · exact empty
    have full : Join f.1 (cell W ℓ cl) q.1 := ec ▸ join_comm hj.1
    have next : ∀ u ∈ T.sem (R.at γ), ∀ b w, Join f.1 (cell W ℓ (cl.setHeld true)) b → Join b u w →
        Designated.SC.EffAtR .nb L (D ∪ supp u) (r.den γ) (w, Obs.obs m (insert R.lv O)) := by
      intro u hu b w joined inv
      have supported : supp w ⊆ D ∪ supp u := by
        rw [psupp hw inv, psupp hw joined, supp_cell_setHeld, ← psupp hw full]
        exact Finset.union_subset_union_left hqD
      obtain ⟨y, hy, hyw⟩ := join_assoc joined inv
      apply cont .nb tag γ _ _ _ (hD.trans Finset.subset_union_left) supported
      refine ⟨(y, Obs.obs m (insert R.lv O)), f, ⟨(u, Obs.obs m (insert R.lv O)),
        (cell W ℓ (cl.setHeld true), Obs.none),
        ⟨(emp, Obs.obs m (insert R.lv O)), (u, Obs.none), ⟨rfl, rfl⟩, ⟨hu, rfl⟩, join_obs u _⟩,
        ⟨rfl, rfl, prec⟩, ⟨join_comm hy, Obs.join_none_right _⟩⟩, hf, join_comm hyw, ?_⟩
      rw [tok]
      exact Obs.join_none_right _
    constructor
    · exact Pool.ValidRuns.acquire hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
        (Model.mt_noInvent hi hw) T.sem_smul (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
        sup rfl full (fun u hu b w hb hj' => (next u hu b w hb hj').1)
    · exact Reserved.NbR.iff_nb.mpr (Nb.acquire hw full sup
        (fun u hu b w hb hj' => Reserved.NbR.iff_nb.mp (next u hu b w hb hj').2))

end SSA.RunEffects.Judgment
