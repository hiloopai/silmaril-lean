module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffAlg.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/EffAlg.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

namespace CEffAlg

variable (𝓔 : CEffAlg T) {Γ : Ctx S}

theorem has_fx {π : Pred} {ε : 𝓔.E Γ} : (𝓔.fx ε).has π ↔ 𝓔.pred π ε := by
  cases π <;> exact Iff.rfl

theorem fx_seq (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.seq ε ε')) :=
  ⟨𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _⟩

theorem fx_join (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.join ε ε')) :=
  ⟨𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _⟩

theorem fx_par (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.par ε ε')) :=
  ⟨𝓔.pred_par _ _ _, 𝓔.pred_par _ _ _, 𝓔.pred_par _ _ _⟩

theorem fx_wk {A : S.Ty} (ε : 𝓔.E Γ) : (𝓔.fx (𝓔.wk (A := A) ε)).le (𝓔.fx ε) :=
  ⟨𝓔.pred_wk _ _, 𝓔.pred_wk _ _, 𝓔.pred_wk _ _⟩

/-- `1` has every predicate. -/
theorem fx_one_le (φ : Fx) : (𝓔.fx (𝓔.one (Γ := Γ))).le φ :=
  ⟨fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _, fun _ => 𝓔.pred_one _⟩

theorem fx_le {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') : (𝓔.fx ε).le (𝓔.fx ε') :=
  ⟨𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h⟩

/-- (F6): the order is kept under a stronger assertion. -/
theorem le_conseq {P P' : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') (hP : P'.Entails P) :
    𝓔.le P' ε ε' :=
  𝓔.le_env h fun γ ⟨_, hw⟩ => ⟨_, hP γ hw⟩

/-- (F6): the order is kept under a frame. -/
theorem le_frame {P : CAssn T Γ} (F : CAssn T Γ) {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') :
    𝓔.le (P.star F) ε ε' :=
  𝓔.le_env h fun _ ⟨_, _, _, hp, _, _⟩ => ⟨_, hp⟩

/-- (F10), with the predicates as the meaning of the effect. -/
theorem wkBound {A : S.Ty} (P : CAssn T (A :: Γ)) (ε : 𝓔.E (A :: Γ)) :
    ∃ ε' : 𝓔.E Γ, 𝓔.le P ε (𝓔.wk ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  obtain ⟨ε', hle, h⟩ := 𝓔.wk_bound P ε
  exact ⟨ε', hle, (h _).2, (h _).2, (h _).2⟩

/-- (F5), on generators: **`det` gives `nb`**.  `nb` holds of every generator (`nb_act`,
`nb_observe`, `nb_fork`, `nb_detach`, `nb_newlock`, `nb_release`, `nb_destroy`) but `⟨join(v)⟩`,
`⟨acquire(v)⟩`, and of these `det` does not hold; `⟨acquire₁(v)⟩` may have `nb` and has not `det`.
It is not a law of effects: the rule `det` keeps its premise `nb(ε')`. -/
theorem nb_of_det_joinT (v : Tm S .pure Γ (.base T.tid)) (h : 𝓔.pred .det (𝓔.joinT v)) :
    𝓔.pred .nb (𝓔.joinT v) :=
  absurd h (𝓔.not_joinT .det v)

theorem nb_of_det_acquire (v : Tm S .pure Γ (.base T.lck)) (h : 𝓔.pred .det (𝓔.acquire v)) :
    𝓔.pred .nb (𝓔.acquire v) :=
  absurd h (𝓔.not_acquire .det v)

theorem nb_of_det_acquire1 (v : Tm S .pure Γ (.base T.lck))
    (h : 𝓔.pred .det (𝓔.acquire1 v)) : 𝓔.pred .nb (𝓔.acquire1 v) :=
  (𝓔.pred_acquire1 .det v h).elim

/-- The effect of a generator `g`, whose predicates are among those of `φ`, followed by a
continuation with the predicates of `δ` when it has those of `ε`. -/
theorem fx_gen {φ δ : Fx} (g ε : 𝓔.E Γ) (hg : ∀ π, 𝓔.pred π g → φ.has π)
    (hδ : ∀ π, 𝓔.pred π ε → δ.has π) : (φ.both δ).le (𝓔.fx (𝓔.seq g ε)) :=
  Fx.le_iff.2 fun π hπ =>
    Fx.has_both.2 ⟨hg π (𝓔.pred_seq _ _ _ (𝓔.has_fx.1 hπ)).1,
      hδ π (𝓔.pred_seq _ _ _ (𝓔.has_fx.1 hπ)).2⟩

/-- A predicate of `ε` holds of `ε` weakened. -/
theorem has_wk {A : S.Ty} {π : Pred} {ε : 𝓔.E Γ} (h : 𝓔.pred π ε) :
    (𝓔.fx (𝓔.wk (A := A) ε)).has π :=
  𝓔.has_fx.2 (𝓔.pred_wk π ε h)

end CEffAlg

end Ref

end SSA.Vff77e904
