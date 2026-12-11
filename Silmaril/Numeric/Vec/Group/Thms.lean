module

public import Silmaril.Numeric.Vec.Group.Defs
public import Silmaril.Numeric.Vec.Thms

public section

namespace Silmaril.Numeric.Vec

variable {α : Type*} {g k : Nat}

@[devectorize] theorem group_apply (x : Vec α (g * k)) (i : Fin g) (j : Fin k) :
    group x i j = x (finProdFinEquiv (i, j)) := rfl

@[devectorize] theorem flatten_apply (x : Vec (Vec α k) g) (i : Fin (g * k)) :
    flatten x i = x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := rfl

theorem group_flatten (x : Vec (Vec α k) g) : group (flatten x) = x := by
  funext i j
  simp only [devectorize, Equiv.symm_apply_apply]

theorem flatten_group (x : Vec α (g * k)) : flatten (group x) = x := by
  funext i
  simp only [devectorize, Prod.mk.eta, Equiv.apply_symm_apply]

/-- A horizontal fold in each permuted group, with a separate index map per source group. -/
theorem reduce_group_gather {β : Type*} (step : β → α → β) (b : β)
    (p : Fin g → Fin g) (q : Fin g → Fin k → Fin k) (x : Vec α (g * k)) (i : Fin g) :
    map (reduce step b) (gather p (mapIdx (fun a v => gather (q a) v) (group x))) i =
      Fin.foldl k (fun acc j => step acc (x (finProdFinEquiv (p i, q (p i) j)))) b := by
  simp only [devectorize]

end Silmaril.Numeric.Vec
