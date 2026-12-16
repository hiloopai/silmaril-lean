module

public import Silmaril.SSA.Krishnaswami.Thread.FMap.Thms
public import Silmaril.SSA.Krishnaswami.Par.Sub.Thms

/-! Resources for a new countermodel to unrestricted pool uniformity
in the concurrent semantics of Neel Krishnaswami's *ssa-v2*. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity

open SSA Nom

/-- A well-founded tree of countable branching. Any countable family
of ranks has a common parent. -/
inductive Rank where
  | leaf
  | branch (children : ℕ → Rank)

instance : Nominal ℤ Rank := Nominal.discrete _ _
scoped instance : Nominal ℤ ℕ := Nominal.discrete _ _

/-- A rank step takes an immediate subtree. -/
def Rank.child (b : Rank) : Rank → Prop
  | .leaf => False
  | .branch f => ∃ i, f i = b

/-- An entry has a round index and either a rank or a predecessor name. -/
abbrev Credit := ℕ × (Rank ⊕ ℤ)

/-- Compatibility at consecutive indices. A ranked cell forces the next
cell to be ranked lower. A linked cell admits another link only by name. -/
def permits (key : ℤ) : (Rank ⊕ ℤ) → (Rank ⊕ ℤ) → Prop
  | .inl a, .inl b => b.child a
  | .inl _, .inr _ => False
  | .inr _, .inl _ => True
  | .inr _, .inr prev => prev = key

/-- Exclusive cells indexed by fresh names. -/
abbrev Ledger := FMap ℤ (Excl Credit)

/-- The compatibility condition is hereditary under taking a submap. -/
def Valid (m : Ledger) : Prop :=
  ∀ a b i x y, m.val a = some ⟨(i, x)⟩ → m.val b = some ⟨(i + 1, y)⟩ → permits a x y

end SSA.Pool.PoolTraces.Uniformity
