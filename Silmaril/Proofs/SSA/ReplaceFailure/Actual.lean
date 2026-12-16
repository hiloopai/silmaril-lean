module

public import Silmaril.Proofs.SSA.ReplaceFailure.Trip

/-! The outer instance uses the identity producer. Its generated name
is existentially hidden and absent from the caller's argument. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Nom Ref SepAlg BaseStructure
variable {Γ Δ : Ctx S}

theorem trip_ren (ρ : Ren Γ Δ) : trip.ren ρ = trip := by
  change RTm.slet (.lam (arm.ren ρ.lift)) issue = _
  rw [arm_ren]

theorem body_ren (ρ : Ren Γ Δ) : body.ren ρ = body := by
  change RTm.slet (.lam fresh) (trip.ren ρ) = _
  rw [trip_ren]

theorem hidden : ReplaceEndpoints.hidden Q = .emp := by
  refine Assn.ext fun ⟨γ, a⟩ => ?_
  ext w
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (Standard.freshExit_iff ..).mpr
    ⟨0, by rw [Weakening.empty_support]; simp, h⟩⟩

theorem producer : Der sg E (.reg .tot (.arr U (ReplaceEndpoints.hidden Q) .one) done .emp Fx.one) := by
  rw [hidden]
  exact .app .stoup .unit (Fx.one_le _)

theorem fresh_type : Der sg E (.reg .tot (K (Γ := Γ)) fresh .emp Fx.detNb) := by
  exact .subEffectReg (𝓔 := E) (ε := Fx.detNb.both Fx.one) (.new (𝓔 := E) (ε := Fx.one)
    (.conseq (.app .stoup (.var .z) (Fx.one_le _)) (fun _ _ h => h.1)))
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

theorem caller : Der sg E (.reg .part (K (Γ := [])).wk body
    ((ReplaceEndpoints.hidden Q).star Assn.emp) Fx.detNb) := by
  let σ := Subst.ofRen (Ren.wk (Γ := []) (A := U))
  have h := der_subst (heapSubst ℕ) trip_type σ (by
    rintro ⟨γ, u⟩
    change supp (𝔸 := ℕ) (I.substEnv σ ((γ, u) : I.env [U])) = supp ((γ, u) : I.env [U])
    unfold σ
    rw [Model.substEnv_ofRen, Model.renEnv_wk, supp_cons, Std.supp_punit, Finset.union_empty])
  simp only [subst, σ, ← wk_eq_subst, RTm.wk, trip_ren] at h
  have t : Der sg E (.reg .part (zeroU (Γ := [U])) trip .emp Fx.one) := h
  have f := Der.forgetReg (fresh_type (Γ := [U, U]))
  have ff : Der sg E (.reg .part ((K (Γ := [U])).wk (A := U)) fresh (Assn.emp.star Assn.emp) Fx.detNb) := by
    rw [Std.star_emp]
    exact f
  have d := ReplaceEndpoints.compose (E := E) (δ := Fx.detNb) (F := .emp) t ff (Fx.le_refl _)
  rw [hidden]
  exact .subEffectReg d ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

end SSA.ReplaceFailure.Proofs
