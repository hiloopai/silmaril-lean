module

public import Silmaril.Proofs.SSA.RecordDerivations.Inputs

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

variable {Δ : Ctx sig} {ρ : Ren Γ Δ} {A : sig.Ty}

private def Faithful (ρ : Ren Γ Δ) := ∀ X, Function.Injective (@ρ X)

private theorem faithful_lift (h : Faithful ρ) : Faithful (ρ.lift (A := A)) := by
  intro B a b e
  cases a <;> cases b <;> simp only [Ren.lift] at e
  · rfl
  · cases e
  · cases e
  · exact congrArg Var.s (h _ (Var.s.inj e))

private theorem val_inj {ε : Eff} (v w : Tm sig ε Γ A) (hp : ε = .pure) (h : Faithful ρ)
    (e : v.ren ρ = w.ren ρ) : v = w := by
  induction v generalizing Δ <;> cases hp <;> cases w <;> simp only [Tm.ren] at e <;>
    (first | rfl | injection e) <;> subst_vars <;> congr 1 <;>
    first | apply h | apply_assumption
  all_goals first
    | rfl | assumption | exact eq_of_heq (by assumption)
    | exact faithful_lift h | exact faithful_lift (faithful_lift h)

private def Onto (N : Type) [DecidableEq N] [Infinite N] (ρ : Ren Γ Δ) :=
  Function.Surjective ((model N).renEnv ρ)

private theorem onto_lift (h : Onto N ρ) : Onto N (ρ.lift (A := A)) := by
  rintro ⟨γ, a⟩
  obtain ⟨δ, rfl⟩ := h γ
  exact ⟨(δ, a), Model.renEnv_lift ..⟩

private theorem assn_inj {P Q : Assn (model N) Γ} (h : Onto N ρ)
    (e : P.ren ρ = Q.ren ρ) : P = Q := by
  apply Assn.ext
  intro γ
  obtain ⟨δ, rfl⟩ := h γ
  exact congrArg (fun R => R.sat δ) e

private theorem ren_inj {p : sig.CTy} (v w : RTm (model N) Γ l p)
    (h : Faithful ρ) (s : Onto N ρ) (e : v.ren ρ = w.ren ρ) : v = w := by
  induction v generalizing Δ <;> cases w <;> simp only [RTm.ren] at e <;>
    (first | rfl | injection e) <;> subst_vars <;> congr 1 <;>
    first | apply val_inj | apply assn_inj | apply_assumption
  all_goals first
    | rfl | assumption | exact eq_of_heq (by assumption)
    | exact faithful_lift h | exact faithful_lift (faithful_lift h)
    | exact onto_lift s | exact onto_lift (onto_lift s)

theorem wk_inj {p : sig.CTy} (a : (model N).ty A) {v w : RTm (model N) Γ l p}
    (e : v.wk (A := A) = w.wk) : v = w :=
  ren_inj v w (fun _ _ _ h => Var.s.inj h) (fun γ => ⟨(γ, a), Model.renEnv_wk ..⟩) e

end SSA.RecordDerivations.Proofs
