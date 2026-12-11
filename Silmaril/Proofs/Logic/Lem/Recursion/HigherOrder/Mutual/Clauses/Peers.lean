module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Proofs
open Core
open scoped Shallow
open Probe (start xs)
variable {D : TypeModel} (isa : Bool) (δ : TyEnv 1)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem eval_body (ρ : Env δ (peers xs sig).val.ctx) (i : Fin 2) (ls : List (δ 0).carrier) (b : Bool) :
    ((origin isa).matrix.decision i).eval (start isa).model δ ρ ls b =
      match ls with
      | [] => if i = 0 then b else false
      | _ :: tl => if i = 0 then ρ (1 : Fin 2) tl b else ρ (0 : Fin 2) tl b := by
  obtain rfl | rfl := two i <;> cases isa <;> cases ls <;> lem_rfl

theorem agreement :
    step (origin isa).matrix.bodies (start isa).model δ =
      (demand _).step (m := Id) (@Elaboration.World.model (start isa) D) := by
  funext f ⟨i,ls⟩ b
  let s := (peers xs sig).property
  change (s.outward ((origin isa).matrix.decision i)).eval (start isa).model δ (env f) ls b = _
  rw [← s.eval_inward, s.in_out]
  refine (eval_body isa δ _ i ls b).trans ?_
  have p : s.env δ (env f) (0 : Fin 2) = env f 0 := eq_of_heq (Matrix.peer (xs := xs) δ f (0 : Fin 2))
  have q : s.env δ (env f) (1 : Fin 2) = env f 1 := eq_of_heq (Matrix.peer (xs := xs) δ f (1 : Fin 2))
  rw [p, q]
  obtain rfl | rfl := two i <;> cases ls <;> rfl

theorem rows_iff {F : Fragment} (M : Model F) (f : Table sig δ Id) :
    Rows (env f 0) (env f 1) ↔ f = (demand F).evalStructural (checked F) M δ := by
  rw [Group.evalStructural_eq, ← ((demand F).structural_total (checked F) M δ).solves_iff]
  constructor
  · rintro ⟨a,b,c,d⟩
    funext ⟨i,ls⟩ y
    obtain rfl | rfl := two i <;> cases ls
    · exact (a y).symm
    · exact (b _ _ y).symm
    · exact (c y).symm
    · exact (d _ _ y).symm
  · intro eq
    have hit (i : Fin 2) (ls : List (δ 0).carrier) (y : Bool) :=
      congrFun (congrFun eq.symm ⟨i,ls⟩) y
    exact ⟨hit 0 [], fun x tl => hit 0 (x :: tl), hit 1 [], fun x tl => hit 1 (x :: tl)⟩

theorem public_rows {F : Fragment} (M : Model F) (v : Model exports.fragment) :
    Family.table exports.instances v = (demand F).evalStructural (checked F) M ↔
      ∀ η, Rows (v _ (exports.symbol 0) η) (v _ (exports.symbol 1) η) := by
  rw [funext_iff]
  refine forall_congr' fun η => ((rows_iff η M _).symm.trans ?_)
  rw [eq_of_heq (exports.at_instance v 0 η), eq_of_heq (exports.at_instance v 1 η)]
  rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Proofs
