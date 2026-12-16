module

public import Silmaril.SSA.BaseInsertion.Signature.ActionRules

/-!
# Instances of the heap schemas under value substitution and framing

This is the shape and side-condition part of Neel Krishnaswami's §4.7.
The typing presupposition is at the actual instance (§4).
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom SepAlg Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {k : sig.LTy}
  {P Q : Assn (model N) Γ} {r s : RTm (model N) Γ k .reg}

private theorem pt_subst (l : Tm sig .pure Γ loc) (v : Tm sig .pure Γ value) (σ : Subst Γ Δ) :
    (pt (N := N) l v).substS σ = pt (l.subst σ) (v.subst σ) := by
  refine Assn.ext fun δ => ?_
  simp only [Assn.substS, Assn.map, pt, Model.val_subst]

private theorem any_subst (l : Tm sig .pure Γ loc) (σ : Subst Γ Δ) :
    (ptAny (N := N) l).substS σ = ptAny (l.subst σ) := by
  refine Assn.ext fun δ => ?_
  simp only [Assn.substS, Assn.map, ptAny, Model.val_subst]

private theorem side (σ : Subst Γ Δ) (F : Assn (model N) Δ) (h : P.Entails (Q.star .top)) :
    ((P.substS σ).star F).Entails ((Q.substS σ).star .top) := by
  rintro δ w ⟨u, f, hp, _, hj⟩
  obtain ⟨p, q, hq, _, hk⟩ := h ((model N).substEnv σ δ) hp
  obtain ⟨v, _, hl⟩ := join_assoc hk hj
  exact ⟨p, v, hq, trivial, hl⟩

theorem heap_instance (h : HeapRule P r s) (σ : Subst Γ Δ) (F : Assn (model N) Δ) :
    HeapRule ((P.substS σ).star F) (r.subst σ) (s.subst σ) := by
  cases h with
  | commute f g v u e e' t hp =>
    simp only [RTm.subst, Tm.subst_wk, subst_ren_swap]
    refine .commute f g _ _ (e.subst σ) (e'.subst σ) _ ?_
    simpa only [csubst] using side σ F hp
  | read l w r hp =>
    simp only [RTm.subst, subst_subst₁]
    exact .read _ _ _ (by simpa only [pt_subst] using side σ F hp)
  | writeSame l w r hp =>
    simp only [RTm.subst, Tm.subst, subst_wk]
    exact .writeSame _ _ _ (by simpa only [pt_subst] using side σ F hp)
  | _ =>
    simp only [RTm.subst, Tm.subst, Tm.up_pure, Subst.lift, subst_wk, Tm.subst_wk,
      Assn.substS_wk, subst_havoc, pt_subst, any_subst]
    rule_by_tag SSA.BaseInsertion.Signature.HeapRule

private theorem precise_subst (σ : Subst Γ Δ) (h : Silmaril.SSA.FixIgnores.Precise Q) :
    Silmaril.SSA.FixIgnores.Precise (Q.substS σ) := by
  intro δ
  rw [← Assn.substS_wk, RTm.fam_substS]
  exact h _

theorem havoc_instance (h : HavocRule P r s) (σ : Subst Γ Δ) (F : Assn (model N) Δ) :
    HavocRule ((P.substS σ).star F) (r.subst σ) (s.subst σ) := by
  cases h with
  | commute f Q v e r hf hq hp =>
    simp only [subst_havoc, RTm.subst, Assn.substS_wk]
    refine .commute f _ _ (e.subst σ) _ hf (precise_subst σ hq) ?_
    simpa only [csubst] using side σ F hp
  | past f Q v e r hq hp =>
    simp only [subst_havoc, RTm.subst, Assn.substS_wk]
    refine .past f _ _ (e.subst σ) _ (precise_subst σ hq) ?_
    simpa only [csubst] using side σ F hp

end SSA.BaseInsertion.Signature.Proofs
