module

public import Silmaril.SSA.Analysis.Defs
public import Silmaril.SSA.SimpleProfiles.Thms

/-! # Guarded queries for SimpleProfiles, Silmaril's sequential byte-heap
interpretation of Neel Krishnaswami's typed SSA. -/

@[expose] public section

namespace Silmaril.SSA.Analysis.Memory

open SimpleProfiles

/-- Absolute half-open window of the typed load or store. -/
def span (op : Access) (p : BitVec 64) : Span :=
  match op with
  | .load t off | .store t off => window t p off

/-- Use exactly the grant list checked by the interpreter for this operation. -/
def permitted (g : Grants) (op : Access) (p : BitVec 64) : Prop :=
  match op with
  | .load t off => Allowed g.reads t p off
  | .store t off => Allowed g.writes t p off

instance (g : Grants) (op : Access) (p : BitVec 64) : Decidable (permitted g op p) := by
  cases op <;> unfold permitted <;> infer_instance

def Separate (g : Grants) (a b : Access) (p q : BitVec 64) : Prop :=
  permitted g a p ∧ permitted g b q ∧ (span a p).disjoint (span b q)
  deriving Decidable

/-- Require two nonempty, finite sets and check the Cartesian product.
Losing correlations can only make this criterion more restrictive. -/
def Separates (g : Grants) (a b : Access) : Values (BitVec 64) → Values (BitVec 64) → Prop
  | .known xs, .known ys => xs ≠ [] ∧ ys ≠ [] ∧ ∀ p ∈ xs, ∀ q ∈ ys, Separate g a b p q
  | _, _ => False

-- Decide bounded quantifiers by traversing the lists, never the 64-bit address space.
attribute [local instance high] List.decidableBAll

instance (g : Grants) (a b : Access) (xs ys : Values (BitVec 64)) :
    Decidable (Separates g a b xs ys) := by
  cases xs <;> cases ys <;> unfold Separates <;> infer_instance

inductive Alias where
  | noAlias
  | mayAlias
  deriving Repr, DecidableEq

/-- Only `noAlias` has a positive guarantee. Feed the query checked pointer
facts at the same point and the grants of the actual invocation. -/
def alias (g : Grants) (a b : Access) (xs ys : Values (BitVec 64)) : Alias :=
  if Separates g a b xs ys then .noAlias else .mayAlias

end Silmaril.SSA.Analysis.Memory
