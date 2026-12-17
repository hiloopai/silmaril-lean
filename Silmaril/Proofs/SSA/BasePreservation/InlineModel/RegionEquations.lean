module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Allocation
public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Commutation
public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.LabelEquations

/-! # Region equations and simultaneous soundness for all four judgments

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Proofs

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

theorem region_eq {c : Rule} (n : Unframed c) (v : Next c (.eqReg L r s P)) : Interpreted (.eqReg L r s P) := by
  intro a
  cases v with
  | reflReg h =>
    have b := (h.2 a _ Keys.permit).none
    exact ⟨b, b, AgreeReg.refl _ _⟩
  | symmReg h =>
    obtain ⟨b, d, e⟩ := h.2 a
    exact ⟨d, b, e.symm⟩
  | transReg h g =>
    obtain ⟨b, _, e⟩ := h.2 a
    obtain ⟨_, d, f⟩ := g.2 a
    exact ⟨b, d, e.trans f⟩
  | conseqEq h sub =>
    obtain ⟨b, d, e⟩ := h.2 a
    have u := Assn.star_mono_left sub (a.cells none)
    exact ⟨b.conseq u, d.conseq u, e.conseq u⟩
  | narrowEq h sub =>
    obtain ⟨b, d, e⟩ := h.2 a
    have u := (sub.star (a.cells none)).sound
    exact ⟨ValidReg.narrow Std.equivariant b u, ValidReg.narrow Std.equivariant d u, e⟩
  | orEq h g =>
    obtain ⟨b, d, e⟩ := h.2 a
    obtain ⟨b', d', e'⟩ := g.2 a
    rw [Assn.or_star_eq]
    exact ⟨ValidReg.or b b', ValidReg.or d d', e.or e'⟩
  | exEq h =>
    have b := h.2 a.wk
    rw [instrument_wk, instrument_wk, Keys.cells_wk, ← LTyR.wk_star] at b
    rw [Std.ex_star]
    exact ⟨ValidReg.ex Std.noInvent Heap.w1 b.1, ValidReg.ex Std.noInvent Heap.w1 b.2.1, AgreeReg.ex b.2.2⟩
  | botEq =>
    rw [Assn.bot_star_eq]
    exact ⟨fun _ => holdsL_empty _ _ _ _, fun _ => holdsL_empty _ _ _ _, AgreeReg.bot _ _⟩
  | frameEq => exact (n.2.2.2.1 rfl).elim
  | effEq h e => exact (eqReg_congr (LTyR.star_set_eq e _)).mp (h.2 a)
  | @congApp _ _ _ _ R _ _ _ _ v₂ h e =>
    obtain ⟨b, d, f⟩ := h.2 a
    refine ⟨ValidReg.app b _, (ValidReg.app d _).conseq ?_, AgreeReg.app f e⟩
    intro γ w h
    change w ∈ star (_ : Set (Heap N)) _ at h
    obtain ⟨u, v, g, k, j⟩ := h
    exact ⟨u, v, by rw [← e γ]; exact g, k, j⟩
  | congLet e h =>
    have b := h.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at b
    exact ⟨ValidReg.let_ b.1, ValidReg.let_ (b.2.1.conseq (fun γ _ w =>
      ⟨w.1, w.2.trans (e γ.1).symm⟩)), AgreeReg.let_ e b.2.2⟩
  | congLetpair e h =>
    have b := h.2 a.wk.wk
    rw [Keys.cells_wk, Keys.cells_wk, ← LTyR.wk_star, ← LTyR.wk_star,
      ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at b
    exact ⟨ValidReg.letpair b.1, ValidReg.letpair (b.2.1.conseq (fun γ _ w =>
      ⟨w.1, (e γ.1.1).trans w.2⟩)), AgreeReg.letpair e b.2.2⟩
  | congCase e h h' =>
    have b := h.2 a.wk
    have d := h'.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at b
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at d
    exact ⟨(ValidReg.case b.1 d.1).none,
      (ValidReg.case (b.2.1.conseq (fun γ _ w => ⟨w.1, (e γ.1).trans w.2⟩))
        (d.2.1.conseq (fun γ _ w => ⟨w.1, (e γ.1).trans w.2⟩))).none, AgreeReg.case e b.2.2 d.2.2⟩
  | congOp _ e h => exact cong_op e h.1 h.2 a
  | congSletReg h g =>
    obtain ⟨b, d, e⟩ := h.2 a
    obtain ⟨b', d', e'⟩ := g.2 a
    exact ⟨ValidReg.slet Std.equivariant Std.noInvent Heap.w1 b ((validReg_none_set_iff .none).mpr b'),
      ValidReg.slet Std.equivariant Std.noInvent Heap.w1 d ((validReg_none_set_iff .none).mpr d'),
      AgreeReg.slet Std.equivariant Std.noInvent Heap.w1 b'.typ e e'⟩
  | congInhale h =>
    have b := h.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at b
    exact ⟨(ValidReg.inhale Std.equivariant Std.noInvent Heap.w1 b.1).none,
      (ValidReg.inhale Std.equivariant Std.noInvent Heap.w1 b.2.1).none,
      AgreeReg.inhale Std.equivariant Std.noInvent Heap.w1 b.2.2⟩
  | congExhale e hd h =>
    have b := h.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at b
    rw [Std.star_assoc]
    exact ⟨(ValidReg.exhale Std.equivariant Std.noInvent Heap.w1 e hd b.1).none,
      (ValidReg.exhale Std.equivariant Std.noInvent Heap.w1 e hd b.2.1).none,
      AgreeReg.exhale Std.equivariant Std.noInvent Heap.w1 e hd b.2.2⟩
  | congObserve e hf h =>
    have b := h.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at b
    rw [Std.star_assoc]
    exact ⟨(ValidReg.observe Std.equivariant Std.noInvent Heap.w1 e hf b.1).none,
      (ValidReg.observe Std.equivariant Std.noInvent Heap.w1 e hf b.2.1).none,
      AgreeReg.observe Std.equivariant Std.noInvent Heap.w1 e hf b.2.2⟩
  | congNew h =>
    have b := h.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star, ← Assn.pure_wk_eq Assn.isPure_fresh] at b
    exact ⟨(ValidReg.new Std.equivariant Std.noInvent Heap.w1 b.1).none,
      (ValidReg.new Std.equivariant Std.noInvent Heap.w1 b.2.1).none,
      AgreeReg.new Std.equivariant Std.noInvent Heap.w1 b.2.2⟩
  | arrBeta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_one]
    exact AgreeReg.of_eq (fun γ => RTm.den_app_lam _ _ γ) _
  | letBeta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_one]
    exact AgreeReg.of_eq (fun γ => RTm.den_let_beta _ _ γ) _
  | prodBeta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_two]
    exact AgreeReg.of_eq (fun γ => RTm.den_pair_beta _ _ _ γ) _
  | prodEta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_pair, instrument_one]
    exact AgreeReg.of_eq (fun γ => RTm.den_letpair_eta _ _ γ) _
  | sumBetaL b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_one]
    exact AgreeReg.of_eq (fun γ => RTm.den_case_inl _ _ _ γ) _
  | sumBetaR b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_one]
    exact AgreeReg.of_eq (fun γ => RTm.den_case_inr _ _ _ γ) _
  | sumEta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_top, instrument_one]
    exact AgreeReg.of_eq (fun γ => RTm.den_case_eta _ _ γ) _
  | stoupBetaReg b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_ssubst]
    exact AgreeReg.of_eq (fun γ => RTm.den_slet_beta _ _ γ) _
  | zeroEta w b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact AgreeReg.of_eq (fun γ => ((Md).val w γ).elim) _
  | rewrite t p b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    rw [instrument_one, instrument_one]
    exact AgreeReg.rewrite (fun γ h => p γ (Assn.nonempty_of_star h)) (instrument a.wk t)
  | observeLaw e r h g b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    rw [instrument, instrument_one]
    exact (AgreeReg.observeLaw Std.equivariant Std.noInvent Heap.w1 e h g _).frame _
  | exhaleWeaken e r h g b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact (AgreeReg.exhaleWeaken Std.equivariant Std.noInvent Heap.w1 e h g _).frame _
  | exhaleInhale r h b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    rw [instrument_havoc]
    exact (AgreeReg.exhaleInhale Std.equivariant Std.noInvent Heap.w1 h _).frame _
  | newDiscard r b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    rw [instrument, instrument_wk]
    exact AgreeReg.newDiscard Std.equivariant Std.noInvent Heap.w1 _ _
  | newCommOp b d => exact new_op b.2 d.2 a
  | inhaleInhale b d =>
    have x := b.2 a _ Keys.permit
    have y := d.2 a _ Keys.permit
    refine ⟨x.none, y.none, ?_⟩
    simp only [instrument, instrument_swap] at x y ⊢
    exact AgreeReg.inhaleInhale Std.equivariant Std.noInvent Heap.w1 x y
  | exhaleExhale p q b d =>
    have x := b.2 a _ Keys.permit
    have y := d.2 a _ Keys.permit
    refine ⟨x.none, y.none, ?_⟩
    simp only [instrument, instrument_swap] at x y ⊢
    exact AgreeReg.exhaleExhale Std.equivariant Std.noInvent Heap.w1 p q x y
  | newCommInhale b d =>
    have x := b.2 a _ Keys.permit
    have y := d.2 a _ Keys.permit
    refine ⟨x.none, y.none, ?_⟩
    simp only [instrument, instrument_swap] at x y ⊢
    exact AgreeReg.newCommInhale Std.equivariant Std.noInvent Heap.w1 x y
  | newCommExhale b d =>
    have x := b.2 a _ Keys.permit
    have y := d.2 a _ Keys.permit
    refine ⟨x.none, y.none, ?_⟩
    simp only [instrument, instrument_swap] at x y ⊢
    exact AgreeReg.newCommExhale Std.equivariant Std.noInvent Heap.w1 x y
  | newCommObserve b d =>
    have x := b.2 a _ Keys.permit
    have y := d.2 a _ Keys.permit
    refine ⟨x.none, y.none, ?_⟩
    simp only [instrument, instrument_swap] at x y ⊢
    exact AgreeReg.newCommObserve Std.equivariant Std.noInvent Heap.w1 x y
  | newCommNew b d =>
    have x := b.2 a _ Keys.permit
    have y := d.2 a _ Keys.permit
    refine ⟨x.none, y.none, ?_⟩
    simp only [instrument, instrument_swap] at x y ⊢
    exact AgreeReg.newCommNew Std.equivariant Std.noInvent Heap.w1 x y
  | ghostAssnInhale _ he b | ghostAssnExhale _ he b | ghostAssnObserve _ he b =>
    obtain rfl := Assn.ext he
    have x := (b.2 a _ Keys.permit).none
    exact ⟨x, x, AgreeReg.refl _ _⟩
  | inhaleExhale r h g b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_wk]
    exact AgreeReg.inhaleExhale Std.equivariant Std.noInvent Heap.w1 Std.w2 h g _
  | newInhaleExhale r h g b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_wk]
    exact AgreeReg.newInhaleExhale Std.equivariant Std.noInvent Heap.w1 Std.w2 h g _
  | newInhale r h b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact AgreeReg.newInhale Std.equivariant Std.noInvent Heap.w1 h _ _
  | havocIdem h b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    have x := b.2 a _ Keys.permit
    simp only [instrument_havoc] at x ⊢
    exact AgreeReg.havocIdem Std.equivariant Std.noInvent Heap.w1 Std.w2 h x
  | havocAbsorb p h b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    have x := b.2 a _ Keys.permit
    simp only [instrument_havoc] at x ⊢
    exact AgreeReg.havocAbsorb Std.equivariant Std.noInvent Heap.w1 Std.w2 p h x
  | ax _ _ h => exact h.elim
  | discard r h p b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_wk]
    exact AgreeReg.discard Std.equivariant Std.noInvent Heap.w1 (h.2 a _ Keys.permit) p _
  | duplicate r h p b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_wk, instrument_one]
    exact AgreeReg.duplicate Std.equivariant Std.noInvent Heap.w1 (h.2 a _ Keys.permit) p _
  | commuteRo r h p g q b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_wk, instrument_swap]
    exact AgreeReg.commuteRo Std.equivariant Std.noInvent Heap.w1 (h.2 a _ Keys.permit) p (g.2 a _ Keys.permit) q _
  | det b nb d det h =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    have x := (h.2 a).2.2
    rw [instrument_choice] at x
    exact AgreeReg.det Std.equivariant Std.noInvent Heap.w1 (b.2 a _ Keys.permit) nb (d.2 a _ Keys.permit) det x
  | replace r h nb x y _ b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_insert]
    exact agrees_replace h.1 h.2 nb x y a _

theorem sound {j : Site.J N} (h : Proven j) : Interpreted j := by
  apply induction_step (R := Unframed) (motive := Interpreted) _ ((der_iff_noFrame (heap_frame N)).mp h)
  intro c j u v
  have f : Next c j := step_mono (fun _ d => ⟨toDer d.1, d.2⟩) v
  cases j with
  | reg => exact regions u f
  | lab => exact labels u f
  | eqReg => exact region_eq u f
  | eqLab => exact label_eq u f

end Proofs

end SSA.BasePreservation.InlineModel
