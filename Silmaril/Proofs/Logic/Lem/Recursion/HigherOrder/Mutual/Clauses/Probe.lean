module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.Proofs
open Core
open scoped Shallow
variable {D : TypeModel} (isa : Bool) (c : Case) (δ : TyEnv 0) (f : Table sig δ Id)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem eval_body (ρ : Env δ (peers xs sig).val.ctx) (i : Fin 2) (x y : Bool) :
    ((origin isa c).matrix.decision i).eval (start isa).model δ ρ x y = next c (ρ (0 : Fin 2)) (ρ (1 : Fin 2)) i x y := by
  obtain rfl | rfl := two i <;> cases isa <;> cases c <;> cases x <;> cases y <;> lem_rfl

theorem unfold_step (i : Fin 2) (x y : Bool) :
    step (origin isa c).matrix.bodies (start isa).model δ f ⟨i,x⟩ y =
      next c (env f 0) (env f 1) i x y := by
  let s := (peers xs sig).property
  change (s.outward ((origin isa c).matrix.decision i)).eval (start isa).model δ (env f) x y = _
  rw [← s.eval_inward, s.in_out, eval_body]
  have p : s.env δ (env f) (0 : Fin 2) = env f 0 := eq_of_heq (Matrix.peer (xs := xs) δ f (0 : Fin 2))
  have q : s.env δ (env f) (1 : Fin 2) = env f 1 := eq_of_heq (Matrix.peer (xs := xs) δ f (1 : Fin 2))
  rw [p, q]

theorem answer_at (choice : Bool) (i : Fin 2) :
    env (Family.table exports.instances (@candidate c D choice) δ) i = answer c choice i :=
  eq_of_heq (exports.at_instance (candidate c choice) i δ)

private theorem at_next (i : Fin 2) :
    env (step (origin isa c).matrix.bodies (start isa).model δ f) i = next c (env f 0) (env f 1) i :=
  funext fun x => funext fun y => unfold_step isa c δ f i x y

theorem solves (choice : Bool) : Family.solutions exports.instances (origin isa c).matrix.bodies
    ⟨D, (start isa).model⟩ (candidate c choice) := by
  intro δ
  funext ⟨i,x⟩ y
  let t := Family.table exports.instances (@candidate c D choice) δ
  change env (step _ _ δ t) i x y = env t i x y
  rw [at_next]
  unfold t
  rw [answer_at, answer_at, answer_at]
  obtain rfl | rfl := two i <;> cases c <;> cases x <;> cases y <;> rfl

theorem twice (valid : c ≠ .cycle) :
    let u := step (origin isa c).matrix.bodies (start isa).model δ
    u (u f) = Family.table exports.instances (candidate c false) δ := by
  dsimp only
  funext ⟨i,x⟩ y
  change env (step _ _ δ (step _ _ δ f)) i x y = env (Family.table _ _ δ) i x y
  rw [at_next, at_next, at_next, answer_at]
  cases c
  case cycle => contradiction
  all_goals obtain rfl | rfl := two i <;> cases x <;> cases y <;> rfl

theorem agreement :
    step (origin isa .given).matrix.bodies (start isa).model δ =
      (demand _).step (m := Id) (@Elaboration.World.model (start isa) D) := by
  funext f ⟨i,x⟩ y
  refine (unfold_step isa .given δ f i x y).trans ?_
  obtain rfl | rfl := two i <;> cases x <;> rfl

theorem bounded (F : Fragment) (M : Model F) (z : Key sig δ) :
    (demand F).eval M δ 2 z = some (Family.table exports.instances (candidate .given false) δ z) := by
  obtain ⟨i,x⟩ := z
  change _ = some (env (Family.table exports.instances (candidate .given false) δ) i x)
  rw [answer_at]
  obtain rfl | rfl := two i <;> cases x <;> rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Probe.Proofs
