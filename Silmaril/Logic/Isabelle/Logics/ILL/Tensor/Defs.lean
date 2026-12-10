module

public import Silmaril.Logic.Isabelle.Logics.ILL.Defs

/-! # The positive tensor fragment over the free commutative monoid of atoms -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ILL.Restricted

inductive Tensor : Formula → Prop where
  | atom (i : ℕ) : Tensor (.atom i)
  | tens {a b} : Tensor a → Tensor b → Tensor (.tens a b)

/-- Split tensors and leave every other formula intact. -/
def factors : Formula → Context
  | .tens a b => factors a ++ factors b
  | p => [p]

/-- A native resource model tracking occurrences of just the selected atom. -/
def tally (p : Formula) : Model :=
  ⟨counting, fun i => {([Formula.atom i].count p : ℕ)}⟩

end Silmaril.Logic.Isabelle.Logics.ILL.Restricted
