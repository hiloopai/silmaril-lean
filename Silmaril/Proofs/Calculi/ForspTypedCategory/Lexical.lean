module

public import Silmaril.Calculi.ForspTypedCategory.Defs

/-! # Shadowed bindings cannot influence a typed continuation -/

namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open ForspTyped

variable {Γ Δ : Ctx} {s t : Shape}

private theorem visible_bind {ρ σ : Env Γ} (h : Visible ρ σ) {a : Ty}
    (v : a.Meaning) (name : String) :
    Visible (Γ := (name, a) :: Γ) (v, ρ) (v, σ) := by
  intro x b r
  cases r with
  | here => rfl
  | there _ r => exact h _ _ r

private theorem code_agrees (p : Code Γ s Δ t) {x y : Env Γ × s.Meaning}
    (h : Visible x.1 y.1 ∧ x.2 = y.2) :
    Visible (p.denote x).1 (p.denote y).1 ∧ (p.denote x).2 = (p.denote y).2 := by
  induction p with
  | skip => exact h
  | seq _ _ ih ig => exact ig (ih h)
  | num | quote => exact ⟨h.1, congrArg (Prod.mk _) h.2⟩
  | bind key _ =>
    obtain ⟨ρ, xs⟩ := x
    obtain ⟨σ, ys⟩ := y
    obtain ⟨he, rfl⟩ := h
    exact ⟨visible_bind he xs.1 key, rfl⟩
  | get ref | word ref _ => exact ⟨h.1, congrArg₂ Prod.mk (h.1 _ _ ref) h.2⟩
  | thunk p ih =>
    have eq : (fun v => (p.denote (x.1, v)).2) = (fun v => (p.denote (y.1, v)).2) :=
      funext fun v => (ih (x := (x.1, v)) (y := (y.1, v)) ⟨h.1, rfl⟩).2
    exact ⟨h.1, congrArg₂ Prod.mk eq h.2⟩
  | call ref =>
    refine ⟨h.1, ?_⟩
    change ref.read x.1 x.2 = ref.read y.1 y.2
    rw [h.1 _ _ ref, h.2]
  | op prim => exact ⟨h.1, congrArg prim.denote h.2⟩

public theorem respects_visible {A B : Interface} (f : Arrow A B) {x y : A.Space} (h : Agree A x y) :
    Agree B (f.act x) (f.act y) := by
  obtain ⟨p, _, ha⟩ := f.realized
  rw [← ha]
  exact code_agrees p h

end Silmaril.Calculi.ForspTypedCategory.Proofs
