module

public import Silmaril.Logic.SetTheory.Inductive.Semantics
public import Silmaril.Logic.SetTheory.Nat

@[expose] public section

/-!
# Pure membership formulas for ω, Kuratowski pairs and graph entries

Each formula below is written in the scoped membership syntax `Inductive.Formula n`, without
function symbols. Its free variables are given explicitly as context indices. Under each binder
the indices are shifted by `Fin.succ`, and the bound variable is index `0`. `Coding.Thms` proves
that in Lean's `ZFSet` these formulas define exactly `∅`, the von Neumann successor, the
inductive sets, `omega` (as the least inductive set), unordered pairs, `ZFSet.pair` and
membership of a pair in a graph.
-/

namespace Silmaril.Logic.SetTheory.Inductive.Coding

/-- `x = ∅`. -/
def isEmptyAt {n : Nat} (x : Fin n) : Formula n := .all (.neg (.mem 0 x.succ))

/-- `y = x ∪ {x}`. -/
def isSuccAt {n : Nat} (y x : Fin n) : Formula n :=
  .all (.iff (.mem 0 y.succ) (.disj (.mem 0 x.succ) (.eq 0 x.succ)))

/-- `y` contains `∅` and is closed under successor. -/
def isInductiveAt {n : Nat} (y : Fin n) : Formula n :=
  .conj (.ex (.conj (.mem 0 y.succ) (isEmptyAt 0)))
    (.all (.imp (.mem 0 y.succ) (.ex (.conj (.mem 0 y.succ.succ) (isSuccAt 0 (Fin.succ 0))))))

/-- `x = ω`: `x` is inductive and contained in every inductive set. -/
def isOmegaAt {n : Nat} (x : Fin n) : Formula n :=
  .conj (isInductiveAt x)
    (.all (.imp (isInductiveAt 0) (.all (.imp (.mem 0 x.succ.succ) (.mem 0 (Fin.succ 0))))))

/-- `z = {a, b}`. -/
def isUPairAt {n : Nat} (z a b : Fin n) : Formula n :=
  .all (.iff (.mem 0 z.succ) (.disj (.eq 0 a.succ) (.eq 0 b.succ)))

/-- `p = (a, b)` as the Kuratowski pair `{{a}, {a, b}}`. -/
def isPairAt {n : Nat} (p a b : Fin n) : Formula n :=
  .all (.iff (.mem 0 p.succ) (.disj (isUPairAt 0 a.succ a.succ) (isUPairAt 0 a.succ b.succ)))

/-- `(i, v) ∈ f`: the graph `f` has the entry `i ↦ v`. -/
def isEntryAt {n : Nat} (f i v : Fin n) : Formula n :=
  .ex (.conj (.mem 0 f.succ) (isPairAt 0 i.succ v.succ))

/-- `x ∈ ω`, through an existentially bound witness for `ω`. -/
def isNatAt {n : Nat} (x : Fin n) : Formula n := .ex (.conj (isOmegaAt 0) (.mem x.succ 0))

/-- The closed sentence asserting that ω exists. -/
def omegaExists : Sentence := .ex (isOmegaAt 0)

end Silmaril.Logic.SetTheory.Inductive.Coding
