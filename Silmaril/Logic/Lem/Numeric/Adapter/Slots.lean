module

public import Silmaril.Logic.Lem.Numeric.Solver.Defs

/-! # Ordinary and numeric arguments observed in a symbolic type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

variable {m n l k : Nat}

structure Slots (m l n k : Nat) where
  types : List (Fin m × Ty n k) := []
  sizes : Solver.Equations l k := []

def Slots.append (a b : Slots m l n k) : Slots m l n k :=
  ⟨a.types ++ b.types, a.sizes ++ b.sizes⟩

/-- Collect proposals through identical nominal heads. Recheck the entire
observed types after solving, including repeated ordinary parameters. -/
def collect : Ty m l → Ty n k → Slots m l n k
  | .param i, a => { types := [(i, a)] }
  | .list t, .list a => collect t a
  | .arr t u, .arr a b | .prod t u, .prod a b => (collect t a).append (collect u b)
  | .named c xs ts, .named d ys us =>
    if h : c = d then
      let sizes := List.ofFn fun i => (xs i, ys (h ▸ i))
      let args := List.ofFn fun i => collect (ts i) (us (h ▸ i))
      args.foldl Slots.append { sizes }
    else {}
  | _, _ => {}
termination_by structural a _ => a

end Silmaril.Logic.Lem.Numeric.Adapter
