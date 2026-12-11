module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Proofs
open Core Generation
variable {n m : Nat} {s : Shape n m} {fields : Fin s.count → Type} {i : Fin m}

theorem from_to (t : Tree s fields i) : fromLayout (toLayout t) = t := by
  induction t with
  | node k xs sub ih =>
    exact congrArg (Tree.node k xs) (funext ih)

theorem to_from (t : Tree (layout s) fields i) : toLayout (fromLayout t) = t := by
  induction t with
  | node k xs sub ih =>
    exact congrArg (Tree.node k xs) (funext ih)

theorem field_eq (h : Fixed s) (D : TypeModel) (δ : TyEnv n) (k : Fin s.count) :
    @Env _ _ D δ (s.ctor k).locals.types = @Env _ _ D Fin.elim0 ((layout s).ctor k).locals.types := by
  let _ := D
  apply congrArg (fun f : Fin (s.ctor k).locals.arity → Type => ∀ j, f j)
  funext j
  apply congrArg HOL.Pointed.carrier
  rw [← h k j, Ty.denote_subst]
  exact congrArg (fun ν => (((layout s).ctor k).locals.types j).denote ν) (funext fun z => z.elim0)

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Proofs
