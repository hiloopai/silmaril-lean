module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Absorb
public import Silmaril.Proofs.SSA.AssertionFlowcharts.PureLoop.Variant

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

variable (t : RTm I Γ (.prod k j) (.lab j)) (γ : I.env Γ)

/-- A silent recursive edge, oriented for well-founded induction. -/
abbrev Edge (y x : I.lab j) := t.den γ x = Tree.ret (.inr y)

/-- Accessibility allows a final round to diverge inside a nested fix. -/
abbrev FiniteAt (x : I.lab j) := Acc (Edge t γ) x

variable {t γ} {x y : I.lab j}

theorem finite_of_return (h : Tree.dagger (t.den γ) x ≠ ⊥) : FiniteAt t γ x := by
  obtain ⟨a, path, last, _⟩ := Tree.dagger_ne_bot h
  have lift {x y} (q : Tree.Silent (t.den γ) x y) : FiniteAt t γ y → FiniteAt t γ x := by
    induction q with
    | refl => exact id
    | step e _ ih =>
      intro h
      refine .intro _ (fun _ f => ?_)
      obtain rfl := Sum.inr.inj (Tree.ret_inj (f.symm.trans e))
      exact ih h
  exact lift path (.intro _ (fun b hb => (last b hb).elim))

theorem infinite_step (h : ¬ FiniteAt t γ x) : ∃ y, Edge t γ y x ∧ ¬ FiniteAt t γ y := by
  by_contra no
  exact h (.intro _ fun y he => Classical.byContradiction (fun hy => no ⟨y, he, hy⟩))

theorem move_edge (π : FinPerm N) (h : Edge t γ y x) : Edge t (π • γ) (π • y) (π • x) :=
  (RTm.den_smul π t γ x).symm.trans ((congrArg (π • ·) h).trans (Tree.smul_ret ..))

theorem move_finite (π : FinPerm N) (h : FiniteAt t γ x) : FiniteAt t (π • γ) (π • x) := by
  induction h with
  | intro x _ ih =>
    refine .intro _ (fun y hy => ?_)
    have e := move_edge π⁻¹ hy
    rw [inv_smul_smul, inv_smul_smul] at e
    simpa only [smul_inv_smul] using ih _ e

theorem move_infinite (π : FinPerm N) (h : ¬ FiniteAt t γ x) : ¬ FiniteAt t (π • γ) (π • x) := by
  intro a
  apply h
  simpa only [inv_smul_smul] using move_finite π⁻¹ a

variable (t)

/-- Embed the environment and record argument in a ghost type.
Restrict the decrease relation to accessible silent back edges. -/
theorem variant :
    ∃ (O : S.Ty) (f : I.env (j.erase :: Γ) → I.ty O) (ρ : I.ty O → I.ty O → Prop),
      (∀ (π : FinPerm N) x, f (π • x) = π • f x) ∧
      (∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n)) ∧ WellFounded ρ ∧
      ∀ γ x y, FiniteAt t γ x → Edge t γ y x → ρ (f (γ, y)) (f (γ, x)) := by
  obtain ⟨O, f, inj, sm⟩ := PureLoop.Proofs.pack I (j.erase :: Γ)
  let ρ := fun m n => ∃ γ x y, FiniteAt t γ x ∧ Edge t γ y x ∧
    m = f (γ, y) ∧ n = f (γ, x)
  refine ⟨O, f, ρ, sm, ?_, ?_, fun γ x y hx he => ⟨γ, x, y, hx, he, rfl, rfl⟩⟩
  · rintro π _ _ ⟨γ, x, y, hx, he, rfl, rfl⟩
    exact ⟨π • γ, π • x, π • y, move_finite π hx, move_edge π he, (sm π _).symm, (sm π _).symm⟩
  · have acc {γ x} (hx : FiniteAt t γ x) : Acc ρ (f (γ, x)) := by
      induction hx with
      | intro x _ ih =>
        constructor
        rintro _ ⟨_, _, y, _, he, rfl, eq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (inj eq)
        exact ih y he
    refine ⟨fun n => .intro n ?_⟩
    rintro _ ⟨γ, x, y, hx, he, rfl, _⟩
    exact acc (hx.inv he)

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
