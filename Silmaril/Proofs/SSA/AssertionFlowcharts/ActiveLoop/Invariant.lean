module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.RulesFix

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

local notation "I" => ActiveLoop.model
local notation "p" => select ActiveLoop.model.M
variable {Γ : Ctx sig} {l k j j' : sig.LTy}

variable {e : EffAlg I}

@[expose] def observes (m : ℕ) : Judg I e → Prop
  | .eqReg _ r s P => RegionSame m r s P
  | .eqLab _ t u M => LabelSame m t u M
  | .reg .. | .lab .. => True

abbrev Large (P : ℕ → Prop) := ∃ m, ∀ n, m ≤ n → P n

private theorem lift₁ {P Q : ℕ → Prop} (h : Large P) (f : ∀ n, P n → Q n) : Large Q :=
  ⟨h.choose, fun n hn => f n (h.choose_spec n hn)⟩

private theorem lift₂ {P Q R : ℕ → Prop} (h : Large P) (g : Large Q)
    (f : ∀ n, P n → Q n → R n) : Large R :=
  ⟨max h.choose g.choose, fun n hn =>
    f n (h.choose_spec n ((le_max_left ..).trans hn)) (g.choose_spec n ((le_max_right ..).trans hn))⟩

private theorem at_least (n : ℕ) : Large (fun i => n ≤ i) := ⟨n, fun _ => id⟩

private theorem reg_eq {r s : RTm I Γ l .reg} {P : Assn I Γ}
    (h : ∀ γ, r.den γ = s.den γ) : Large (fun m => RegionSame m r s P) :=
  ⟨0, fun _ _ γ _ _ _ _ _ => by rw [h γ]; exact refl⟩

private theorem lab_eq {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : ∀ γ, t.den γ = u.den γ) : Large (fun m => LabelSame m t u M) :=
  ⟨0, fun _ _ γ _ _ _ _ _ _ _ => by rw [h γ]; exact refl⟩

/-- In this model all control equations preserve the selected
observation. No restriction is placed on intermediate terms. -/
theorem invariant {q : Judg I e} {d : Der (specs I) e q} (h : ControlEq d) :
    Large (fun m => observes m q) := by
  have sound {q : Judg I e} (d : Der (specs I) e q) : q.Valid :=
    Der.sound equivariant noInvent w1 w2 valid (fun _ _ _ _ h => h.elim) d
  induction h with
  | reflReg => exact ⟨0, fun _ _ _ _ _ _ _ _ => refl⟩
  | symmReg _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ w hp i hi hg => symm (ih γ w hp i hi hg)
  | transReg _ _ a b =>
    apply lift₂ a b
    intro m a b
    exact fun γ w hp i hi hg => trans (a γ w hp i hi hg) (b γ w hp i hi hg)
  | @conseqEq _ _ _ _ _ _ _ _ h _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ w hp => ih γ w (h γ hp)
  | narrowEq _ ih | effEq _ ih => exact ih
  | orEq _ _ a b =>
    apply lift₂ a b
    intro m a b
    exact fun γ w hp => hp.elim (a γ w) (b γ w)
  | @exEq Γ _ _ A _ _ _ _ _ ih =>
    apply lift₂ ih (at_least (capacity Γ + width A))
    intro m ih big γ w hw i hi hg
    obtain ⟨x, hp, hx⟩ := ex_witness hw hg (big.trans hi)
    have hh := ih (γ, x) w hp i hi (small_pair hg hx)
    rwa [RTm.den_wk, RTm.den_wk] at hh
  | botEq => exact ⟨0, fun _ _ _ _ hp => hp.elim⟩
  | frameEq _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ _ ⟨w, _, hp, _⟩ => ih γ w hp
  | reflLab => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ => refl⟩
  | symmLab _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ x w hp i hi hg hx => symm (ih γ x w hp i hi hg hx)
  | transLab _ _ a b =>
    apply lift₂ a b
    intro m a b
    exact fun γ x w hp i hi hg hx => trans (a γ x w hp i hi hg hx) (b γ x w hp i hi hg hx)
  | @subEq _ _ _ _ _ _ _ _ _ h _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ x w hp => ih γ x w (h.sound.1 γ x hp)
  | narrowEqLab _ ih => exact ih
  | frameEqLab _ ih =>
    apply lift₁ ih
    intro m ih γ x w hp
    rw [LTyR.at_star] at hp
    obtain ⟨a, _, ha, _⟩ := hp
    exact ih γ x a ha
  | @effEqLab _ _ _ _ _ _ _ _ _ _ _ h _ ih =>
    apply lift₁ ih
    intro m ih γ x w hp
    rw [← LTyR.at_eq_of_set_eq h] at hp
    exact ih γ x w hp
  | congFst _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ x w hp i hi hg hx => ih γ (.inl x) w hp i hi hg (small_inl.mpr hx)
  | congSnd _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ x w hp i hi hg hx => ih γ (.inr x) w hp i hi hg (small_inr.mpr hx)
  | congPair _ _ a b =>
    apply lift₂ a b
    intro m a b
    rintro γ (x | x) w hp i hi hg hx
    · exact a γ x w hp i hi hg (small_inl.mp hx)
    · exact b γ x w hp i hi hg (small_inr.mp hx)
  | congLam _ ih =>
    apply lift₁ ih
    intro m ih
    exact fun γ x w hp i hi hg hx => ih (γ, x) w hp i hi (small_pair hg hx)
  | @congFix _ _ _ _ _ _ _ _ _ _ _ _ dt _ _ a b =>
    apply lift₂ a b
    intro m a b
    exact cong_fix (eqLab_iff.mp (sound dt)).1 a b
  | @congSletLab _ _ _ _ _ _ _ _ _ s _ _ ds _ _ a b =>
    apply lift₂ a b
    intro m a b γ x w hp i hi hg hx
    apply bind (b γ x w hp i hi hg hx)
    intro y n q
    obtain ⟨⟨u, hu⟩, hy⟩ := post hg (lab_supp s hg hx) ((eqLab_iff.mp (sound ds)).1 γ x) hp q
    exact a γ y u hu n (hi.trans (mono q)) (small_mono (mono q) hg) hy
  | @congApp _ _ _ _ _ _ _ _ v v' _ h _ ih =>
    apply lift₁ ih
    intro m ih γ w hp i hi hg
    simp only [RTm.den, ← h γ]
    exact ih γ (model.val v γ) w hp i hi hg (small_val v hg)
  | @congLet _ _ _ _ _ v _ _ _ h _ _ ih =>
    apply lift₁ ih
    intro m ih γ w hp i hi hg
    simp only [RTm.den, ← h γ]
    exact ih (γ, model.val v γ) w ⟨hp, rfl⟩ i hi (small_pair hg (small_val v hg))
  | @congLetpair _ _ _ _ _ _ v _ _ _ h _ _ ih =>
    apply lift₁ ih
    intro m ih γ w hp i hi hg
    simp only [RTm.den, ← h γ]
    have hs := small_val v hg
    have hpair : Small i ((model.val v γ).1, (model.val v γ).2) := hs
    rw [Small, supp_prod, Finset.union_subset_iff] at hpair
    exact ih ((γ, (model.val v γ).1), (model.val v γ).2) w ⟨hp, rfl⟩ i hi
      (small_pair (small_pair hg hpair.1) hpair.2)
  | @congOp _ _ _ f v v' wit F r r' hv _ _ ih =>
    apply lift₁ ih
    intro m ih
    rintro γ _ ⟨_, b, _, hb, _⟩ i hi hg
    simp only [RTm.den, ← hv γ]
    apply bind refl
    intro y n q
    exact ih (γ, y) b ⟨emp, b, trivial, hb, join_comm (join_emp b)⟩ n (hi.trans (mono q))
      (small_pair (small_mono (mono q) hg) (small_action f y))
  | @congCase _ _ _ _ _ _ v _ _ _ _ _ h _ _ _ _ a b =>
    apply lift₂ a b
    intro m a b γ w hp i hi hg
    simp only [RTm.den, ← h γ]
    have hs := small_val v hg
    cases hv : model.val v γ with
    | inl x => rw [hv] at hs; exact a (γ, x) w ⟨hp, hv⟩ i hi (small_pair hg (small_inl.mp hs))
    | inr x => rw [hv] at hs; exact b (γ, x) w ⟨hp, hv⟩ i hi (small_pair hg (small_inr.mp hs))
  | @congSletReg _ _ _ _ _ _ _ _ r _ _ dr _ _ a b =>
    apply lift₂ a b
    intro m a b γ w hp i hi hg
    apply bind (b γ w hp i hi hg)
    intro y n q
    obtain ⟨⟨u, hu⟩, hy⟩ := post hg (reg_supp r hg) ((eqReg_iff.mp (sound dr)).1 γ) hp q
    exact a γ y u hu n (hi.trans (mono q)) (small_mono (mono q) hg) hy
  | andBeta1 => exact lab_eq (RTm.den_fst_pair _ _)
  | andBeta2 => exact lab_eq (RTm.den_snd_pair _ _)
  | andEta => exact lab_eq (RTm.den_pair_eta _)
  | topEta => exact lab_eq (RTm.den_top_eta _ _)
  | arrEta => exact lab_eq (RTm.den_lam_eta _)
  | stoupBetaLab => exact lab_eq (RTm.den_slet_beta _ _)
  | arrBeta => exact reg_eq (RTm.den_app_lam _ _)
  | letBeta => exact reg_eq (RTm.den_let_beta _ _)
  | prodBeta => exact reg_eq (RTm.den_pair_beta _ _ _)
  | prodEta => exact reg_eq (RTm.den_letpair_eta _ _)
  | sumBetaL => exact reg_eq (RTm.den_case_inl _ _ _)
  | sumBetaR => exact reg_eq (RTm.den_case_inr _ _ _)
  | sumEta => exact reg_eq (RTm.den_case_eta _ _)
  | stoupBetaReg => exact reg_eq (RTm.den_slet_beta _ _)
  | @zeroEta _ _ _ _ _ _ _ _ u => exact ⟨0, fun _ _ γ => (model.val u γ).elim⟩
  | @rewrite _ _ _ _ _ _ _ _ _ _ h =>
    refine ⟨0, ?_⟩
    intro _ _ γ w hp i _ _
    rw [RTm.den_subst₁, RTm.den_subst₁, h γ ⟨w, hp⟩]
    exact refl
  | fixBeta => exact lab_eq (RTm.den_fix_beta _ _)
  | fixNat => exact lab_eq (RTm.den_fix_nat _ _ _)
  | fixDiag => exact lab_eq (RTm.den_fix_diag _ _)
  | @fixUnique Γ _ _ _ j O _ _ _ _ _ ρ hρ hwf dt _ _ _ ih =>
    apply lift₂ ih (at_least (capacity Γ + width j.erase + 2 * width O))
    exact fun _ ih big => unique ρ hρ hwf (ValidLab.typ (sound dt)) ih big
  | @fixSim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ _ _ dt _ dh _ _ _ _ ih =>
    apply lift₁ ih
    intro m ih
    exact sim ((typLab_set_iff .one φ).mp (ValidLab.typ (sound dt))) (sound dh) ih

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
