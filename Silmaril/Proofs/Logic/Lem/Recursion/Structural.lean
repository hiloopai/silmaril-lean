module

public import Silmaril.Logic.Lem.Recursion.Structural.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable [TypeModel] {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {a b : Ty n}
  (M : Model F) (δ : TyEnv n)

private def Bounded (small : Fin d → Bool) (ρ : Env δ Γ) (bound : Nat) : Prop :=
  ∀ i, small i = true → argSize δ (Γ i) (ρ i) < bound

private theorem smallerArg_sound (t : Term F Γ a) {small : Fin d → Bool} {ρ : Env δ Γ}
    {bound : Nat} (hb : Bounded δ small ρ bound) (h : smallerArg small t = true) :
    argSize δ a (t.eval M δ ρ) < bound := by
  cases t <;> simp [smallerArg] at h
  exact hb _ h

private theorem structural_body (t : Body F S Γ b) (small : Fin d → Bool) (ρ : Env δ Γ)
    {bound : Nat} (hb : Bounded δ small ρ bound) (h : t.structural small = true) :
    t.calls M (fun x => rank x < bound) ρ := by
  induction t with
  | ret t => trivial
  | branch p yes no hy hn =>
    simp only [Body.structural, Bool.and_eq_true] at h
    simp only [Body.calls]
    split
    · exact hy small ρ hb h.1
    · exact hn small ρ hb h.2
  | call i arg next ih =>
    simp only [Body.structural, Bool.and_eq_true] at h
    refine ⟨smallerArg_sound M δ arg hb h.1, fun v => ih _ _ ?_ h.2⟩
    exact Fin.cases (by simp) (fun i hi => hb i hi)

private theorem structural_rules (r : Rules F S a b) (x : Val δ a) (h : r.structural = true) :
    (r.select δ x).body.calls M (fun y => rank y < argSize δ a x) (r.select δ x).env := by
  cases r with
  | plain t =>
    exact structural_body M δ t _ _ (fun _ h => Bool.noConfusion h) h
  | nat z s =>
    simp only [Rules.structural, Bool.and_eq_true] at h
    cases x with
    | zero => exact structural_body M δ z _ _ (fun i => i.elim0) h.1
    | succ j =>
      refine structural_body M δ s _ _ ?_ h.2
      exact Fin.cases (fun _ => Nat.lt_succ_self j) (fun i => i.elim0)
  | list z c =>
    simp only [Rules.structural, Bool.and_eq_true] at h
    cases x with
    | nil => exact structural_body M δ z _ _ (fun i => i.elim0) h.1
    | cons x xs =>
      refine structural_body M δ c _ _ ?_ h.2
      exact Fin.cases (fun _ => Nat.lt_succ_self xs.length) (by simp)

theorem structural_decreases (g : Group F S) (h : g.structural = true) :
    g.Decreases M (fun x y : Key S δ => rank x < rank y) :=
  fun x => structural_rules M δ _ x.2 (of_decide_eq_true h x.1)

end Silmaril.Logic.Lem.Recursion.Proofs
