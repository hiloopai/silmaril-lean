module

public import Silmaril.SSA.RoundSides.Table.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/-! The two sides of a named SC pool at a cut in Neel Krishnaswami's
§4.15 argument. Only table allocations extend the sides. -/

@[expose] public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- Choose a set of ids at the cut. All existing entries predate both sides. -/
def Sides.start (ids : Finset A) : Sides A := ⟨ids, ∅, ∅⟩

/-- Record new table entries and, for a selected fork, the new child. -/
def Sides.add (m : Sides A) (i : Bool) (entries children : Finset A) : Sides A :=
  if i then ⟨m.ids ∪ children, m.inside ∪ entries, m.outside⟩
  else ⟨m.ids, m.inside, m.outside ∪ entries⟩

/-- The actor is selected exactly when its id belongs to the selected side. -/
def Sides.selected (m : Sides A) (t : A) : Bool := decide (t ∈ m.ids)

/-- New names of a step that actually became entries. A pure heap allocation
adds no entry. A fork adds its id to both sets passed to `add`. -/
def Sides.after (m : Sides A) (t : A) (B : Finset A) (τ : Cfg A S W F X) : Sides A :=
  m.add (m.selected t) (B ∩ (τ.th.dom ∪ τ.lk.dom)) (B ∩ τ.pool.dom)

/-- The new side extends the old one without forgetting any allocation. -/
structure Extends (m n : Sides A) : Prop where
  ids : m.ids ⊆ n.ids
  inside : m.inside ⊆ n.inside
  outside : m.outside ⊆ n.outside

/-- The cut and all recorded names fit in the current reservation. -/
structure Reserved (D₀ : Finset A) (m : Sides A) (D : Finset A) : Prop where
  initial : D₀ ⊆ D
  ids : m.ids ⊆ D
  inside : m.inside ⊆ D
  outside : m.outside ⊆ D

/-- Live ids and their stored parts. In symmetric mode an outbox and its
optional run token must also be safe for the observer to receive. -/
structure Private (m : Sides A) (sym : Bool) (σ : Cfg A S W F X) : Prop where
  live : ∀ t c p, σ.pool.val t = some (c, p) →
    (t ∈ m.inside → t ∈ m.ids) ∧ m.holds sym (m.selected t) p
  result : ∀ t x p, σ.out.val t = some (x, p) → m.permits sym false t ∧ m.holds sym false p

/-- All exclusions at a pool and observer part. Detached waste is never retrieved. -/
structure Separated (sem : F → Set (Part A W F)) (D₀ : Finset A) (m : Sides A)
    (sym : Bool) (σ : Cfg A S W F X) (g : Part A W F) : Prop where
  disjoint : m.Separate D₀
  table : Table sem D₀ m sym σ.toTbl
  threads : Private m sym σ
  observer : m.holds sym false g

/-- The named-state invariant for (X-sym) and for the one-way rule. -/
structure Invariant (sem : F → Set (Part A W F)) (E : Env A W F X)
    [MulAction (FinPerm A) E.Q] (D₀ : Finset A) (sym : Bool) (m : Sides A)
    (s : Finset A × Cfg A S W F X × E.Q) : Prop where
  known : Known E s.1 s.2.1 s.2.2
  reserved : Reserved D₀ m s.1
  separated : Separated sem D₀ m sym s.2.1 (E.part s.2.2)

end SSA.Pool.RoundSides
