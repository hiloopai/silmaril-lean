module

public import Silmaril.Computability.Complexity.Set
public import Mathlib.Computability.RE

/-! # Nat-indexed families of Nat languages

A family `F : Family` assigns a language `F k : Set Nat` to each index `k`.
Two different strengths of class membership are kept apart:

* `Pointwise K F`: every member `F k` lies in the class `K`, with no relation
  between the witnesses for different indices;
* `Uniform K F`: the single graph language `{Nat.pair k n | n ∈ F k}` lies in
  `K`, so one witness serves all indices.

`UniformComputable F` is the corresponding statement for Mathlib's
`ComputablePred` on index–input pairs. The example family is `multiples k`,
the set of multiples of `k`, with `multiples 0 = {0}` and `multiples 1 = univ`.
-/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

/-- A family of Nat languages indexed by Nat. -/
abbrev Family := Nat → NatSet

namespace Family

/-- The graph of a family: `Nat.pair k n` is a member exactly when `n ∈ F k`. -/
def graph (F : Family) : NatSet := {m | m.unpair.2 ∈ F m.unpair.1}

/-- The section of a Nat language `L` at index `k`: the inputs `n` with
`Nat.pair k n ∈ L`. -/
def «section» (L : NatSet) (k : Nat) : NatSet := {n | Nat.pair k n ∈ L}

/-- Every member of the family lies in `K`. -/
def Pointwise (K : Class) (F : Family) : Prop := ∀ k, F k ∈ K

/-- The graph of the family lies in `K`. -/
def Uniform (K : Class) (F : Family) : Prop := graph F ∈ K

/-- The class `K` is closed under taking sections `L ↦ section L k`. -/
def SectionClosed (K : Class) : Prop := ∀ L ∈ K, ∀ k, «section» L k ∈ K

/-- Each member of the family is a computable Nat predicate. -/
def PointwiseComputable (F : Family) : Prop := ∀ k, ComputablePred (· ∈ F k)

/-- Membership `n ∈ F k` is one computable predicate of the pair `(k, n)`. -/
def UniformComputable (F : Family) : Prop :=
  ComputablePred fun p : Nat × Nat => p.2 ∈ F p.1

end Family

/-- The multiples of `k`. Divisibility by zero holds only at zero. -/
def multiples (k : Nat) : NatSet := {n | k ∣ n}

/-- Mod-based decision procedure for `multiples`, total at `k = 0`
(`n % 0 = n`). -/
def multiplesDecide (k n : Nat) : Bool := n % k == 0

end Silmaril.Computability.Complexity.ClassSet
