module

public import Silmaril.SSA.BaseStructure.Standard.Footprints.Defs
public import Silmaril.Proofs.SSA.BaseStructure.Standard.Actions

/-! Extend the existing protection of newly visible names to ghost commands and joins. -/

public section

namespace SSA.BaseStructure.Standard.Proofs.Mask

open Ref Nom SSA.Std SepAlg Footprints
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}

theorem owned_of_exact {P : Assn (model N) Γ} (h : HeapTypicality.Exact P) : Owned P := by
  intro γ w hw
  refine supp_subset fun π hπ => h γ ?_ hw
  have hh := P.smul_mem π γ w hw
  rwa [smul_eq_of_fixes_supp hπ] at hh

variable (g : Mask N Γ Δ) (Q : Assn (model N) (A :: Γ)) (F : Assn (model N) Γ)

theorem receive (h : Known Q) :
    ((Q.substS g.σ.lift).star (g.pre F).wk).Entails (g.lift.pre (Q.star F.wk)) := by
  rintro ⟨δ, a⟩ w ⟨p, q, hp, ⟨hq, he, hs⟩, j⟩
  change p ∈ Q.sat (g.lift.old (δ, a)) at hp
  rw [old_pair] at hp
  obtain ⟨ha, ht⟩ := h _ _ _ hp
  exact (g.pre_pair _ _ _ _).mpr ⟨⟨p, q, hp, hq, j⟩, he, he.mono_left ha,
    (safe_join _ j).mpr ⟨he.mono_left ht, hs⟩⟩

theorem inspect (e : Tm sig .pure Γ A) (h : Owned Q) :
    ((((Q.substS g.σ.lift).subst (e.subst g.σ)).star (g.pre F)).wk.and (Assn.eqTop (e.subst g.σ))).Entails
      (g.lift.pre (((Q.subst e).star F).wk.and (Assn.eqTop e))) := by
  rintro ⟨δ, a⟩ w ⟨⟨p, q, hp, ⟨hq, he, hs⟩, j⟩, hv⟩
  change a = (model N).val (e.subst g.σ) δ at hv
  change p ∈ Q.sat (g.lift.old (δ, (model N).val (e.subst g.σ) δ)) at hp
  rw [old_pair, Model.val_subst] at hp
  rw [Model.val_subst] at hv
  subst a
  have ha := safe_val _ _ e he
  have ht := ((safe_cons _ _ _).mpr ⟨he, ha⟩).mono_left (h _ _ hp)
  exact (g.pre_pair _ _ _ _).mpr ⟨⟨⟨p, q, hp, hq, j⟩, rfl⟩, he, ha,
    (safe_join _ j).mpr ⟨ht, hs⟩⟩

-- Both compound total rules supply a constraint on the first binder.
theorem receive_two (R : Assn (model N) (B :: A :: Γ)) (h : Known R)
    (U : Assn (model N) (A :: Γ)) (V : Assn (model N) (A :: Δ))
    (hv : ∀ δ a w, Safe (g.names δ) (g.old δ) → w ∈ V.sat (δ, a) →
      w ∈ U.sat (g.old δ, a) ∧ Safe (g.names δ) a) :
    (((R.substS g.σ.lift.lift).star (g.pre F).wk.wk).and V.wk).Entails
      (g.lift.lift.pre ((R.star F.wk.wk).and U.wk)) := by
  rintro ⟨⟨δ, a⟩, b⟩ w ⟨⟨p, q, hp, ⟨hq, he, hs⟩, j⟩, hu⟩
  change p ∈ R.sat (g.lift.lift.old ((δ, a), b)) at hp
  rw [old_pair, old_pair] at hp
  obtain ⟨hu, ha⟩ := hv _ _ _ he hu
  obtain ⟨hb, ht⟩ := h _ _ _ hp
  have hs' := (safe_cons _ _ _).mpr ⟨he, ha⟩
  apply (g.lift.pre_pair _ _ _ _).mpr
  rw [old_pair]
  exact ⟨⟨⟨p, q, hp, hq, j⟩, hu⟩, hs', hs'.mono_left hb, (safe_join _ j).mpr ⟨hs'.mono_left ht, hs⟩⟩

theorem parallel_join (R : Assn (model N) (B :: Γ)) :
    (((g.lift.pre Q).wk.star ((g.lift.pre R).ren Ren.wk.lift)).star (g.pre F).wk.wk).Entails
      (g.lift.lift.pre ((Q.wk.star (R.ren Ren.wk.lift)).star F.wk.wk)) := by
  rintro ⟨⟨δ, a⟩, b⟩ w ⟨u, f, ⟨p, q, hp, hq, j⟩, ⟨hf, he, hs⟩, k⟩
  change q ∈ (g.lift.pre R).sat ((model N).renEnv Ren.wk.lift ((δ, a), b)) at hq
  rw [Model.renEnv_lift, Model.renEnv_wk] at hq
  obtain ⟨hp, _, ha, ht⟩ := (g.pre_pair Q δ a p).mp hp
  obtain ⟨hq, _, hb, hv⟩ := (g.pre_pair R δ b q).mp hq
  apply (g.lift.pre_pair _ _ _ _).mpr
  rw [old_pair, safe_cons]
  refine ⟨⟨u, f, ⟨p, q, hp, ?_, j⟩, hf, k⟩, ⟨he, ha⟩, hb,
    (safe_join _ k).mpr ⟨(safe_join _ j).mpr ⟨ht, hv⟩, hs⟩⟩
  change q ∈ R.sat ((model N).renEnv Ren.wk.lift ((g.old δ, a), b))
  rwa [Model.renEnv_lift, Model.renEnv_wk]

end SSA.BaseStructure.Standard.Proofs.Mask
