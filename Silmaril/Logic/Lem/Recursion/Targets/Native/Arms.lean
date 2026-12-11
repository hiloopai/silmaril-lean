module

public import Silmaril.Logic.Lem.Recursion.Ranked.Thms

/-! # Unfolding a curried tail call in the preceding signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Arms
open Core Indreln.Binders
variable {F : Fragment} {n : Nat} {a c b : Ty n}

/-- Bind the recursive function, the input and the accumulator in
that order. All four arms are the original terms. -/
def operator (e : Arms F a c b) (data : Hom Data.fragment F) :
    Term F Fin.elim0 (.arr (.arr a (.arr c b)) (.arr a (.arr c b))) :=
  let insert : Ren Fin.elim0 (one (.arr a (.arr c b))) := fun i => i.elim0
  let both := (insert.push a).push c
  let key := (Directives.Inline.shift (one a) c).comp both
  .lam (.lam (.lam (.app (.app (.app ((Data.cond b).map data) (rename key e.stop))
    (rename both e.result)) (.app (.app (.var 2) (rename key e.next)) (rename both e.update)))))

end Silmaril.Logic.Lem.Recursion.Ranked.Arms
