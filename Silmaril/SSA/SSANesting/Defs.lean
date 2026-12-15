module

public import Silmaril.SSA.Krishnaswami.Ord.Graph.Thms

/-!
# Nesting of ordinary SSA blocks

Neel Krishnaswami, *λ_SSA, ordinary SSA, and the label calculus*, §3.6,
after Leißa and Griebler. These are new definitions on Krishnaswami's
`SSA.Ord.Flow`. See `docs/projects/compilers/ssa-nesting.md`.
-/

@[expose] public section

namespace SSA.Ord.Flow

variable {B X Y : Type} (F : Flow B X Y)

/-- One backwards liveness step. Only jumps to internal blocks propagate names. -/
def transfer (V : Option B → Set X) (n : Option B) : Set X :=
  {x | (x ∈ F.use n ∨ ∃ i, F.edge n i ∧ x ∈ V (some i)) ∧ x ∉ F.bound n}

/-- A finite witness of a use before a binding, including at the use site. -/
inductive Live (x : X) : Option B → Prop
  | here {n} : x ∈ F.use n → x ∉ F.bound n → Live x n
  | back {n i} : F.edge n i → Live x (some i) → x ∉ F.bound n → Live x n

/-- The notes' FV, including free variables of jump targets. -/
def live (n : Option B) : Set X := {x | F.Live x n}

/-- Interface assumptions exclude the parameter and the block's own definitions. -/
def UseFresh : Prop := ∀ n x, x ∈ F.use n → x ∉ F.bound n

/-- The binder comes first. -/
def DirectNest (p n : Option B) : Prop := ∃ x ∈ F.bound p, x ∈ F.live n

/-- Nonempty transitive closure, written p ≻ n in §3.6. -/
abbrev Nests := Relation.TransGen F.DirectNest

/-- Name resolution. In a typed flow the names include their types. -/
structure Consistent : Prop where
  var : ∀ n x, x ∈ F.use n → x ∈ F.inp ∨ ∃ p, x ∈ F.bound p
  label : ∀ n y, y ∈ F.jump n → y ∈ F.exit ∨ ∃ i, F.lab i = y

/-- Condition (N). The local naming convention `UseFresh` is kept separate. -/
structure Nesting : Prop where
  irrefl : ∀ n, ¬ F.Nests n n
  entry : F.live none ⊆ F.inp
  consistent : F.Consistent

/-- The closest nester, with main as the default when there is none. -/
def IsNestParent (p : Option B) (b : B) : Prop :=
  (p = none ∨ F.Nests p (some b)) ∧
    ∀ q, F.Nests q (some b) → q = p ∨ F.Nests q p

/-- Canonical on reachable blocks when only inputs are live at main. -/
noncomputable def nestingTree (b : B) : Option B :=
  Classical.epsilon fun p => F.IsNestParent p b

/-- Delete exactly the unreachable labels, retaining all original names. -/
def reachableFlow : Flow {b // F.Reach (some b)} X Y :=
  F.comap Subtype.val Subtype.val_injective

end SSA.Ord.Flow
