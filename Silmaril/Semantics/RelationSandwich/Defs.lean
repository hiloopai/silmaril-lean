module

public import Silmaril.Semantics.TranslationCeiling.Defs
public import Mathlib.Data.Set.Lattice.Indexed

/-! Bounds on a relation, ordered by increasing precision. -/

@[expose] public section

namespace Silmaril.Semantics

/-- A required lower relation and an allowed upper relation. An inconsistent
pair still records both bounds. -/
abbrev RelationSandwich (A B : Type*) := SetRel A B × (SetRel A B)ᵒᵈ

namespace RelationSandwich

open TranslationCeiling

variable {A B C : Type*}

/-- The lower relation contains required pairs. -/
def lower (S : RelationSandwich A B) : SetRel A B := S.1

/-- The upper relation contains allowed pairs. -/
def upper (S : RelationSandwich A B) : SetRel A B := OrderDual.ofDual S.2

def bounds (L U : SetRel A B) : RelationSandwich A B := (L, OrderDual.toDual U)

def Compatible (S : RelationSandwich A B) (R : SetRel A B) : Prop :=
  S.lower ≤ R ∧ R ≤ S.upper

def Consistent (S : RelationSandwich A B) : Prop := S.lower ≤ S.upper

/-- Only the lower endpoint carries information. -/
def LowerOnly (S : RelationSandwich A B) : Prop := S.upper = ⊤

/-- Only the upper endpoint carries information. -/
def UpperOnly (S : RelationSandwich A B) : Prop := S.lower = ⊥

/-- The endpoints agree, independently of a choice of semantic relation. -/
def Exact (S : RelationSandwich A B) : Prop := S.lower = S.upper

/-- A specific conflict between a requirement and an exclusion. -/
def Conflict (S : RelationSandwich A B) (p : A × B) : Prop :=
  p ∈ S.lower ∧ p ∉ S.upper

def exactly (R : SetRel A B) : RelationSandwich A B := bounds R R

/-- Ordinary relations embed as diagonal bounds. -/
def exactEmbedding : SetRel A B ↪ RelationSandwich A B where
  toFun := exactly
  inj' := fun {_ _} h => congrArg lower h

/-- Lower-bound information is covariant in the supplied relation. -/
def lowerEmbedding : SetRel A B ↪o RelationSandwich A B where
  toFun R := bounds R ⊤
  inj' := fun {_ _} h => congrArg lower h
  map_rel_iff' := ⟨And.left, fun h => ⟨h, le_rfl⟩⟩

/-- Upper-bound information is contravariant in the supplied relation. -/
def upperEmbedding : (SetRel A B)ᵒᵈ ↪o RelationSandwich A B where
  toFun R := bounds ⊥ (OrderDual.ofDual R)
  inj' := fun {_ _} h => congrArg Prod.snd h
  map_rel_iff' := ⟨And.right, fun h => ⟨le_rfl, h⟩⟩

/-- Intersect both endpoints with the same profile. -/
def restrict (S : RelationSandwich A B) (P : SetRel A B) : RelationSandwich A B :=
  bounds (P ⊓ S.lower) (P ⊓ S.upper)

/-- The lower bound is sound and the upper bound complete for the candidate
relation on the given profile. -/
def CompatibleOn (S : RelationSandwich A B) (P R : SetRel A B) : Prop :=
  SoundOn P R S.lower ∧ CompleteOn P R S.upper

def ConsistentOn (S : RelationSandwich A B) (P : SetRel A B) : Prop :=
  (S.restrict P).Consistent

/-- The endpoints have identical membership on the profile. -/
def ExactOn (S : RelationSandwich A B) (P : SetRel A B) : Prop := (S.restrict P).Exact

/-- Soundness on profiled pairs that also satisfy the side relation H. -/
def RelativeSoundOn (P V R H : SetRel A B) : Prop := SoundOn (P ⊓ H) V R

/-- Completeness for valid profiled pairs that also satisfy the side relation H. -/
def RelativeCompleteOn (P V R H : SetRel A B) : Prop := CompleteOn (P ⊓ H) V R

/-- Ordinary relational composition at both endpoints. A single intermediate
artifact witnesses the two legs at each endpoint. -/
def comp (S : RelationSandwich A B) (T : RelationSandwich B C) : RelationSandwich A C :=
  bounds (S.lower.comp T.lower) (S.upper.comp T.upper)

/-- The exact identity for endpointwise composition. -/
def identity (A : Type*) : RelationSandwich A A := exactly SetRel.id

abbrev ConsistentBounds (A B : Type*) := {S : RelationSandwich A B // S.Consistent}

/-- A coarser representation that identifies every inconsistency with one
additional greatest element. -/
noncomputable def collapseConflict (S : RelationSandwich A B) :
    WithTop (ConsistentBounds A B) := by
  classical
  exact if h : S.Consistent then ↑(⟨S, h⟩ : ConsistentBounds A B) else ⊤

end RelationSandwich
end Silmaril.Semantics
