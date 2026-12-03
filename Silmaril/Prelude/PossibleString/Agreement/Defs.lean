module

public import Silmaril.Prelude.PossibleString.Basic

/-! Agreement and refinement of set-valued points on a semantic region. -/

@[expose] public section

namespace Silmaril.PossibleString

universe u v

variable {α : Type u} {β : Type v}

/-- Two points have the same possible values at every address in a region. -/
def AgreeOn (region : Set Nat) (left right : Point α) : Prop :=
  ∀ i ∈ region, left i = right i

/-- The possible values of the left point are included in the right point on a region. -/
def SubOn (region : Set Nat) (left right : Point α) : Prop :=
  ∀ i ∈ region, left i ⊆ right i

/-- The two points are defined at exactly the same addresses in a region. -/
def SameDefinedOn (region : Set Nat) (left right : Point α) : Prop :=
  ∀ i ∈ region, (left i).Nonempty ↔ (right i).Nonempty

/-- Refinement with equality of the defined addresses. -/
def RefinesOnSameSupport (region : Set Nat) (left right : Point α) : Prop :=
  SubOn region left right ∧ SameDefinedOn region left right

/-- The right point agrees wherever the left point has a value. -/
def OnDefinedLeft (region : Set Nat) (left right : Point α) : Prop :=
  ∀ i ∈ region, (left i).Nonempty → left i = right i

/-- Equality is required only where both points have a possible value. -/
def OverlapAgreesOn (region : Set Nat) (left right : Point α) : Prop :=
  ∀ i ∈ region, (left i).Nonempty → (right i).Nonempty → left i = right i

/-- Compatibility is agreement on the common support only. -/
def CompatibleOn (region : Set Nat) (left right : Point α) : Prop :=
  OverlapAgreesOn region left right

/-- Both points are defined at every address in a region. -/
def TotalOn (region : Set Nat) (point : Point α) : Prop :=
  ∀ i ∈ region, (point i).Nonempty

/-- A half-open address range. -/
def Range (start stop : Nat) : Set Nat := Set.Ico start stop

/-- The addresses actually defined by a point inside a region. -/
def ActualSupportOn (region : Set Nat) (point : Point α) : Set Nat :=
  region ∩ support point

/-- Equality of actual supports inside a region. -/
def SameActualSupportOn (region : Set Nat) (left right : Point α) : Prop :=
  ActualSupportOn region left = ActualSupportOn region right

/-- A point has exact support when every address in the declared region is defined. -/
def ExactSupportOn (region : Set Nat) (point : Point α) : Prop :=
  ActualSupportOn region point = region

/-- Inclusion of actual supports inside a region. -/
def ActualSupportSubOn (region : Set Nat) (left right : Point α) : Prop :=
  ActualSupportOn region left ⊆ ActualSupportOn region right

/-- Equality of two declared regions. This is independent of their actual supports. -/
def SameDeclaredFootprint (left right : Set Nat) : Prop := left = right

/-- Optional values preserve a point's defined alternatives and expose absence as `none`. -/
noncomputable def optionPoint (point : Point α) : Point (Option α) := by
  classical
  exact fun i => if h : (point i).Nonempty then some '' point i else {none}

abbrev ByteAgreeOn (region : Set Nat) (left right : BytePoint) : Prop :=
  AgreeOn region left right

abbrev ByteSubOn (region : Set Nat) (left right : BytePoint) : Prop :=
  SubOn region left right

def AgreeOnRange (start stop : Nat) (left right : Point α) : Prop :=
  AgreeOn (Range start stop) left right

/-- Restriction of a point to a region, with absent addresses made empty. -/
noncomputable def restrict (region : Set Nat) (point : Point α) : Point α := by
  classical
  exact fun i => if i ∈ region then point i else ∅

/-- An observation derived from a point at each address. -/
abbrev DerivedObservation (α : Type u) (β : Type v) := Point α → Nat → Set β

def ObservationOn (region : Set Nat) (observe : DerivedObservation α β)
    (left right : Point α) : Prop :=
  ∀ i ∈ region, observe left i = observe right i

end Silmaril.PossibleString
