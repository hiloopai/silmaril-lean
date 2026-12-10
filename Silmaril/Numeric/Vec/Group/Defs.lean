module

public import Silmaril.Numeric.Vec.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Contiguous groups of equally many lanes -/

@[expose] public section

namespace Silmaril.Numeric.Vec

variable {α : Type*} {g k : Nat}

/-- Group `i`, sublane `j` reads lane `j + k * i`. Empty dimensions are allowed. -/
def group (x : Vec α (g * k)) : Vec (Vec α k) g :=
  fun i j => x (finProdFinEquiv (i, j))

def flatten (x : Vec (Vec α k) g) : Vec α (g * k) :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

end Silmaril.Numeric.Vec
