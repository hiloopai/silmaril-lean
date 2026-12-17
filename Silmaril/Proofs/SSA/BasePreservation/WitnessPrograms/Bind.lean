module

public import Silmaril.SSA.BasePreservation.WitnessPrograms.Defs

/-! Bind a witness-dependent region by an empty acquisition and release.
Only the name-free unit binder needs a weakening theorem. -/

public section
namespace SSA.BasePreservation.WitnessPrograms.Proofs
open Ref SSA.Std SepAlg BaseStructure Standard Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {B : sig.Ty} {l : sig.LTy}
  {R : Assn (model N) Γ} {H : Assn (model N) (B :: Γ)} {L : LTyR (model N) Γ l}
  {r : RTm (model N) Γ l .reg} {s t : RTm (model N) (B :: Γ) l .reg} {m : Mode} {ε : Fx}

local notation "E" => HeapTypicality.effects N

theorem offered (γ : (model N).env Γ) (a : (model N).ty B) (w : Heap N) :
    w ∈ (offer R H).sat (γ, a) ↔ w = emp ∧ R.sat γ ⊆ H.sat (γ, a) := by
  change w = emp ∧ ¬ (∃ v, v ∈ R.sat γ ∧ v ∉ H.sat (γ, a)) ↔ _
  exact and_congr_right fun _ => ⟨fun h v k => by_contra fun q => h ⟨v, k, q⟩, fun h ⟨_, k, q⟩ => q (h k)⟩

theorem exact_cover (hp : HeapTypicality.Exact R) (h : R.Entails H.ex) : Covers R H := by
  rintro γ ⟨w, hw⟩
  obtain ⟨a, ha⟩ := h γ hw
  exact ⟨a, fun _ k => (hp γ k hw).symm ▸ ha⟩

private theorem avail (h : Covers R H) (e : ∃ γ, (R.sat γ).Nonempty) : (offer R H).Avail := by
  obtain ⟨δ, hd⟩ := e
  obtain ⟨b, _⟩ := h δ hd
  intro γ w
  have k : ∃ a, R.sat γ ⊆ H.sat (γ, a) := by
    by_cases v : (R.sat γ).Nonempty
    · exact h γ v
    · exact ⟨b, fun u hu => (v ⟨u, hu⟩).elim⟩
  obtain ⟨a, ha⟩ := k
  exact ⟨a, emp, (offered γ a emp).mpr ⟨rfl, ha⟩, w, join_emp w⟩

private theorem det : ∀ δ, (((offer R H).wk (A := .unit)).fam δ).Determinate := by
  rintro δ w f p g q _ _ i j ⟨rfl, _⟩ ⟨rfl, _⟩
  exact ⟨rfl, join_cancel i j⟩

private theorem split : ((offer R H).star R.wk).Entails (((offer R H).wk.subst .unit).star H) := by
  rintro ⟨γ, a⟩ w ⟨p, q, hp, hq, j⟩
  exact ⟨p, q, hp, ((offered γ a p).mp hp).2 hq, j⟩

theorem typed (h : Covers R H) (d : Proven (.reg m L.wk t H ε)) :
    Proven (.reg m L (run R H t) R Fx.none) := by
  by_cases v : ∃ γ, (R.sat γ).Nonempty
  · have w := weaken_nameFree (heapSubst N) d .unit (fun x => supp_punit x)
    have u := Der.exhale (𝓔 := E) (F := H) (ε := ε) .unit (det (R := R) (H := H))
      (Der.conseq w (fun _ _ k => k.1))
    have g := Der.conseq u split
    cases m with
    | part => exact .subEffectReg (.inhale (𝓔 := E) (ε := Fx.detNb.both ε) g) (Fx.le_none _)
    | tot => exact .subEffectReg (.inhaleTotal (𝓔 := E) (ε := Fx.detNb.both ε) (avail h v) g) (Fx.le_none _)
  · exact .subEffectReg (.conseq .bot (fun γ w hw => v ⟨γ, w, hw⟩)) (Fx.le_none _)

theorem congruence (e : Proven (.eqReg L.wk s t H)) :
    Proven (.eqReg L (run R H s) (run R H t) R) := by
  have w := weaken_nameFree (heapSubst N) e .unit (fun x => supp_punit x)
  exact .congInhale (.conseqEq (.congExhale .unit det (.conseqEq w (fun _ _ k => k.1))) split)

theorem close (h : Covers R H) (e : Proven (.eqReg L.wk r.wk t H)) :
    Proven (.eqReg L r (run R H t) R) := by
  by_cases v : ∃ γ, (R.sat γ).Nonempty
  · have left := (Endpoints.region (fun _ _ _ _ k => k) e).1
    have incl : R.Entails H.ex := by
      intro γ w hw
      obtain ⟨a, ha⟩ := h γ ⟨w, hw⟩
      exact ⟨a, ha hw⟩
    have d := Der.conseq (Der.exReg (𝓔 := E) (ε := Fx.none) left) incl
    exact (Der.inhaleExhale r (avail h v) det (typed h left) d).symmReg.transReg (congruence e)
  · exact .conseqEq (.botEq _ _) (fun γ w hw => v ⟨γ, w, hw⟩)

end SSA.BasePreservation.WitnessPrograms.Proofs
