module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.StableSort

/-- Insert from the right of an already processed prefix, represented in
reverse order. Only a strict comparison permits an adjacent exchange.
A comparator fault behaves as a false test and replaces the saved fault. -/
def insertRight {α ε : Type} (before : α → α → Except ε Bool) (value : α) :
    List α → Option ε → List α × Option ε
  | [], fault => ([value], fault)
  | prev :: rest, fault =>
    match before value prev with
    | .ok true =>
      let (placed, newest) := insertRight before value rest fault
      (prev :: placed, newest)
    | .ok false => (value :: prev :: rest, fault)
    | .error error => (value :: prev :: rest, some error)

/-- Continue after comparison faults, returning the last reached one.
No input elements are rebuilt or replaced. -/
def run {α ε : Type} (before : α → α → Except ε Bool) :
    List α → List α → Option ε → List α × Option ε
  | [], reversed, fault => (reversed.reverse, fault)
  | value :: rest, reversed, fault =>
    let (placed, newest) := insertRight before value reversed fault
    run before rest placed newest

def sort {α ε : Type} (before : α → α → Except ε Bool) (values : List α) : List α × Option ε :=
  run before values [] none

end Silmaril.Languages.Starlark.Lists.StableSort
