module

public import Silmaril.Languages.Starlark.Lists.StableSort.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.StableSort

/-- One strict adjacent-swap insertion on the processed reverse prefix. -/
inductive Inserts {α ε : Type} (before : α → α → Except ε Bool → Prop) (value : α) :
    List α → Option ε → List α × Option ε → Prop where
  | first (last : Option ε) : Inserts before value [] last ([value], last)
  | stay {prev : α} {rest : List α} {last : Option ε} :
      before value prev (.ok false) → Inserts before value (prev :: rest) last (value :: prev :: rest, last)
  | fault {prev : α} {rest : List α} {last : Option ε} {error : ε} :
      before value prev (.error error) → Inserts before value (prev :: rest) last (value :: prev :: rest, some error)
  | exchange {prev : α} {rest placed : List α} {last newest : Option ε} :
      before value prev (.ok true) → Inserts before value rest last (placed, newest) →
      Inserts before value (prev :: rest) last (prev :: placed, newest)

inductive Runs {α ε : Type} (before : α → α → Except ε Bool → Prop) :
    List α → List α → Option ε → List α × Option ε → Prop where
  | done (reversed : List α) (last : Option ε) : Runs before [] reversed last (reversed.reverse, last)
  | next {value : α} {rest reversed placed : List α} {last newest : Option ε} {out : List α × Option ε} :
      Inserts before value reversed last (placed, newest) → Runs before rest placed newest out →
      Runs before (value :: rest) reversed last out

end Silmaril.Languages.Starlark.Lists.StableSort
