module

public import Silmaril.Semantics.CallComponent.Defs

@[expose] public section

namespace Silmaril.Semantics.CallDominance

variable {Node : Type*}

/-- A finite directed walk, recording both endpoints. Vertices can repeat. -/
inductive Path (edge : Node → Node → Prop) (target : Node) : Node → List Node → Prop where
  | nil : Path edge target target [target]
  | cons {src next vertices} : edge src next → Path edge target next vertices →
      Path edge target src (src :: vertices)

abbrev Reachable (edge : Node → Node → Prop) (root target : Node) : Prop :=
  Relation.ReflTransGen edge root target

/-- A reachable target is dominated by a vertex that every rooted path visits. -/
def Dominates (edge : Node → Node → Prop) (root through target : Node) : Prop :=
  Reachable edge root target ∧ ∀ vertices, Path edge target root vertices → through ∈ vertices

/-- A concrete form of failure, witnessed by a rooted path that avoids the vertex. -/
def Bypasses (edge : Node → Node → Prop) (root through target : Node) : Prop :=
  ∃ vertices, Path edge target root vertices ∧ through ∉ vertices

/-- Parent links point from ancestor to child. Ancestors are strict. -/
abbrev Ancestor (parent : Node → Option Node) : Node → Node → Prop :=
  Relation.TransGen (fun ancestor child => parent child = some ancestor)

/-- Exact agreement between strict ancestry and strict rooted dominance. This
also excludes parent links at the root and at unreachable nodes. -/
def DominatorTree (edge : Node → Node → Prop) (root : Node) (parent : Node → Option Node) : Prop :=
  ∀ ancestor child, Ancestor parent ancestor child ↔
    Dominates edge root ancestor child ∧ ancestor ≠ child

/-- Same-carrier edge inclusion. Evidence must cover every edge of the narrower
relation, including any possible call represented by an open site. -/
def UpperBound (narrow wide : Node → Node → Prop) : Prop :=
  ∀ ⦃src dst⦄, narrow src dst → wide src dst

/-- `none` is the fresh root, with edges to the supplied entrances. -/
def withRoot (edge : Node → Node → Prop) (entries : Node → Prop) : Option Node → Option Node → Prop
  | none, some dst => entries dst
  | some src, some dst => edge src dst
  | _, none => False

/-- Internal calls of a scoped view. -/
def restrict (edge : Node → Node → Prop) (member : Node → Prop) (src dst : Node) : Prop :=
  member src ∧ member dst ∧ edge src dst

/-- Every ambient entrance and every crossing call contributes its in-scope
target as an entrance. A re-entry after leaving the scope counts again. -/
def entrances (edge : Node → Node → Prop) (member ambient : Node → Prop) (dst : Node) : Prop :=
  member dst ∧ (ambient dst ∨ ∃ src, ¬ member src ∧ edge src dst)

/-- The potential call relation of a component, rooted at its named entries.
`Component.Potential` retains every in-component target of an open site. -/
def componentView {N Site Kind : Type} (c : CallComponent.Component N Site)
    (g : CallComponent.Graph N Site Kind) : Option N → Option N → Prop :=
  withRoot (c.Potential g) (fun dst => ∃ origin, c.HasEntry origin dst)

end Silmaril.Semantics.CallDominance
