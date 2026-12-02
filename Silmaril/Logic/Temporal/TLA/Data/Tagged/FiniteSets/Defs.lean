module

public import Mathlib.Data.Set.Card
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Defs

/-! Mathematical finiteness and cardinality on tagged sets. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- View a tagged set's members as a Lean set of values. -/
def SetData.elements (s : SetData.{u}) : Set Value.{u} := {x | s.mem x}

/-- Finiteness refers to all distinct members of the extensional set. -/
def SetData.Finite (s : SetData.{u}) : Prop := s.elements.Finite

/-- Mathematical cardinality, defined exactly on finite sets. -/
noncomputable def SetData.cardinality (s : SetData.{u}) : Option Nat :=
  open Classical in if s.Finite then some s.elements.ncard else none

inductive FiniteSetOp where
  | isFiniteSet | cardinality
  deriving DecidableEq, Repr

/-- Fix one policy across valuations. Both operators use it on non-sets.
`Cardinality` also uses it on infinite sets. -/
abbrev FiniteSetPolicy := FiniteSetOp → Value.{u} → Value.{u}

noncomputable def Value.isFiniteSet (invalid : FiniteSetPolicy.{u}) (v : Value.{u}) : Value.{u} :=
  match v.asSet with
  | some s => ofProp s.Finite
  | none => invalid .isFiniteSet v

noncomputable def Value.cardinality (invalid : FiniteSetPolicy.{u}) (v : Value.{u}) : Value.{u} :=
  match v.asSet.bind SetData.cardinality with
  | some n => integer (Int.ofNat n)
  | none => invalid .cardinality v

end Silmaril.Logic.Temporal.TLA.Data.Tagged
