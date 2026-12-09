module

public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace Silmaril.Cerberus.Bmc.Cat.Matrix

/-- A canonical clock derived only from the graph: the number of strict
predecessors in its positive closure. -/
def predecessorRank {n : Nat} (m : Matrix n) : Fin n → Nat :=
  let closed := (Cached.close m (vertices n)).1
  let ranks := Vector.ofFn fun a => (Finset.univ.filter fun p => closed p a = true).card
  fun a => ranks[a.val]

end Silmaril.Cerberus.Bmc.Cat.Matrix
