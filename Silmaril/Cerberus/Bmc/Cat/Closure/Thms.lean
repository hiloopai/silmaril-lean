module

public import Silmaril.Cerberus.Bmc.Cat.Closure.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.Closure.Correctness

public section

namespace Silmaril.Cerberus.Bmc.Cat

@[simp] theorem tabulate_apply {n : Nat} (r : Matrix n) (a b : Fin n) :
    tabulate r a b = r a b := Proofs.tabulate_apply r a b

@[simp] theorem mem_vertices {n : Nat} (a : Fin n) : a ∈ vertices n := Proofs.mem_vertices a

theorem Matrix.plus_iff {n : Nat} (r : Matrix n) (a b : Fin n) :
    r.plus.Holds a b ↔ Relation.TransGen r.Holds a b := Proofs.plus_iff r a b

theorem Matrix.acyclic_iff {n : Nat} (r : Matrix n) :
    r.acyclic = true ↔ ∀ a, ¬ Relation.TransGen r.Holds a a := Proofs.acyclic_iff r

end Silmaril.Cerberus.Bmc.Cat
