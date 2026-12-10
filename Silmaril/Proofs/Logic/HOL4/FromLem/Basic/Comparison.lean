module

public import Silmaril.Logic.HOL4.FromLem.Basic.Comparison
import Silmaril.Proofs.Logic.HOL4.FromLem.Assertion

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4
open Silmaril.Logic.HOL4.FromLem Silmaril.Logic.HOL4.FromLem.Family Silmaril.Logic.HOL4.FromLem.Basic

variable {F : Core.Fragment} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}
  (V : Vocabulary n) (x y : Core.Term F Γ a) {T : Core.TypeModel} (M : Core.Model F) (δ : Core.TyEnv n)

theorem compare_iff :
    (compareAt V x y).closed (induced V x y M δ) = true ↔ ∀ ρ, x.eval M δ ρ = y.eval M δ ρ := by
  let b : Binding F (layout V x y) := Lem.ToHOL.Equation.binding x y
  have linked : Segment id b.refs 0 (Lem.ToHOL.refs x ++ Lem.ToHOL.refs y) :=
    fun i r h => by simpa only [Nat.zero_add, b, Lem.ToHOL.Equation.binding, id_eq] using h
  apply closeGround_iff (N := induced V x y M δ) V.parameters.args (V.val δ)
  intro Δ v ρ η vars
  apply (Term.denote_eq_iff _ _ _ _).trans
  let fit := Segment.whole (f := Core.Ref.type) (Lem.ToHOL.refs x ++ Lem.ToHOL.refs y)
  have hx := eval_emit (l := layout V x y) b M δ x _ fit.left linked.left v ρ η vars
  have hy := eval_emit (l := layout V x y) b M δ y _ fit.right linked.right v ρ η vars
  exact ⟨fun h => eq_of_heq (hx.symm.trans ((heq_of_eq h).trans hy)),
    fun h => eq_of_heq (hx.trans ((heq_of_eq h).trans hy.symm))⟩

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic
