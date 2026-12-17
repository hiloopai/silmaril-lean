module

public import Silmaril.Proofs.SSA.HeapGhostLowering.Contexts
import Silmaril.SSA.RuleCorrespondence.Heap

/-! Exactness is needed only for individual uses of replacement.
Afterwards weaken the exhale to a determinate footprint and hide the
selector in the resulting *region* equation. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std SepAlg BaseStructure Standard BasePreservation Escape AllocationCongruence ObservationRelay
open Silmaril.SSA.SpawnLaws (NoInhale noInhale_ren)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {P R : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {c v : RTm (model N) Γ (.arr A) .reg} {ε : Fx}

theorem strong (σ : Subst Γ Δ) {U : Assn (model N) Δ}
    (names : ∀ δ w, w ∈ U.sat δ → Nom.supp (𝔸 := N) w ⊆ Nom.supp ((model N).substEnv σ δ))
    (z : Lowers c v) (h : NoInhale v)
    (d : WithHeap (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) U ε)) :
    WithHeap (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
      (relay true (v.subst σ)) U Fx.nbOnly) ∧
    WithHeap (.eqReg (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (relay true (v.subst σ)) U) := by
  obtain ⟨t, e⟩ := region (lowersSubst z σ) d
  obtain ⟨a, b⟩ := HeapWeakening.region t
  refine ⟨?_, e.transReg b⟩
  rw [relay_subst] at a ⊢
  exact ProtectedNames.tighten (ax := (RuleCorrespondence.baseSpecs N).ax) σ RuleCorrespondence.base_sound
    names (relayed_of_noInhale h) a

local notation "E" => HeapTypicality.effects N

private theorem spec (hd : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate) :
    WithHeap (.reg .part (.arr A .top .one) (RTm.specTm P Q) (P.star .emp) Fx.none) := by
  refine dropFlags (.exhale (𝓔 := E) (ε := Fx.none) .unit hd ?_)
  refine dropFlags (.new (𝓔 := E) (ε := Fx.none) ?_)
  refine dropFlags (.inhale (𝓔 := E) (ε := Fx.one) ?_)
  exact .conseq (.app .stoup (.var .z) (Fx.le_refl _)) (fun _ _ _ => trivial)

private theorem widen (exactR : HeapTypicality.Exact R) (sub : R.Entails P)
    (hd : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate) :
    WithHeap (.eqReg (.arr A .top .one) (RTm.specTm R Q) (RTm.specTm P Q) R) := by
  have h γ : ((R.wk (A := .unit)).fam γ).Determinate := by
    intro _ _ _ _ _ _ _ i j a b
    obtain rfl := exactR γ a b
    exact ⟨rfl, join_cancel i j⟩
  have d : WithHeap (.reg .part (.arr A .top .one) (RTm.specTm P Q) (R.star .emp) Fx.none) :=
    .conseq (spec hd) (by rw [star_emp, star_emp]; exact sub)
  have e : WithHeap (.eqReg (.arr A .top .one) (RTm.specTm P Q) (RTm.specTm R Q) (R.star .emp)) :=
    .exhaleWeaken .unit _ (fun δ => sub δ.1) hd d (spec h)
  rw [star_emp] at e
  exact e.symmReg

private theorem specWk (P : Assn (model N) Γ) (Q : Assn (model N) (A :: Addr :: Γ)) :
    (RTm.specTm P Q).wk (A := B) = RTm.specTm P.wk (Q.ren Ren.wk.lift.lift) := by
  rw [wk_eq_subst]
  simp only [RTm.specTm, RTm.exit, RTm.subst, csubst, subst_skip, Tm.subst, Subst.lift, Tm.up_pure]
  rw [Subst.lift_ofRen, Subst.lift_ofRen, Assn.substS_ofRen, Assn.substS_ofRen, ← Assn.wk_eq_ren]

theorem indexed (σ : Subst Γ Δ) {H : Assn (model N) (B :: Γ)}
    (cover : H.ex = P) (each : HeapTypicality.Exact H)
    (precise : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate) (hq : NoChoice Q)
    (z : Lowers c v) (h : NoInhale v)
    (d : WithHeap (.reg .tot (.arr A ((freshExit (Q.ren (Ren.wk (A := B)).lift.lift)).substS σ.lift.lift) .one)
      (c.subst σ).wk (H.substS σ.lift) ε)) :
    WithHeap (.eqReg (.arr A .top .one) (c.subst σ)
      (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) (P.substS σ)) := by
  have nc : NoChoice (Q.ren (Ren.wk (A := B)).lift.lift) := by
    rw [← Assn.substS_ofRen, ← Subst.lift_ofRen, ← Subst.lift_ofRen]
    exact subst_noChoice hq _
  let p : Parameters.Code N (B :: Γ) := ⟨A, H, _, c.wk, .nbOnly, trivial, each, nc⟩
  have u : Lowers (c.wk (A := B)) v.wk := by
    rw [wk_eq_subst, wk_eq_subst]
    exact lowersSubst z _
  rw [← subst_wk] at d
  have e := compare (p := p) σ.lift (fun _ _ k => k) u ((noInhale_ren v Ren.wk).mpr h) d
  simp only [p, subst_wk, subst_skip] at e
  have b : (H.substS σ.lift).Entails ((P.substS σ).wk) := by
    rw [← cover]
    rintro ⟨γ, y⟩ w hw
    change w ∈ H.sat ((model N).substEnv σ.lift (γ, y)) at hw
    rw [Model.substEnv_lift] at hw
    exact ⟨y, hw⟩
  have f := e.transReg (widen (fun γ => each _) b (fun γ => precise ((model N).substEnv σ γ.1)))
  rw [← specWk] at f
  have out : WithHeap (.eqReg (.arr A .top .one) (c.subst σ)
      (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) (H.substS σ.lift).ex) := .exEq f
  rwa [← Assn.substS_ex, cover] at out

theorem indexed_substitute (σ : Subst Γ Δ) {H : Assn (model N) (B :: Γ)}
    (cover : H.ex = P) (each : HeapTypicality.Exact H)
    (precise : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate) (hq : NoChoice Q)
    (z : Lowers c v) (h : NoInhale v)
    (d : Checked (.reg .tot (.arr A (freshExit (Q.ren (Ren.wk (A := B)).lift.lift)) .one) c.wk H ε)) :
    WithHeap (.eqReg (.arr A .top .one) (c.subst σ)
      (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) (P.substS σ)) := by
  have t := substitute d σ.lift
  simp only [subst, ctx, csubst, subst_wk] at t
  exact indexed σ cover each precise hq z h t

end SSA.HeapGhostLowering.Proofs
