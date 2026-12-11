module

public import Silmaril.Logic.Lem.Datatype.Nested.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Proofs
open Tree
variable {L : Layout} {A : Type} {n : Nat}

theorem join_cut (x : Tree L A n) : joinAt n (cutAt x) = x := by
  induction x with
  | value => rfl
  | @node k c xs ih =>
    cases k with
    | zero => rfl
    | succ m => exact congrArg (Tree.node c) (funext ih)

theorem cut_join (x : Tree L (Layer L A) n) : (join x).cut = x := by
  induction x with
  | value a => cases a; rfl
  | node c xs ih => exact congrArg (Tree.node c) (funext ih)

end Silmaril.Logic.Lem.Datatype.Nested.Proofs
