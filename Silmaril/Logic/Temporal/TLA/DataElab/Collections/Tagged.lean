module

public import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Binders.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.RecordSet.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Except.Defs

/-! The tagged graph and collection adapter for checked source expressions. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Tagged

open Data.Tagged

universe u

@[expose] public section

/-- Inputs to the fixed policy for malformed collection operands. -/
inductive InvalidCollection where
  | setUnion (left right : Value.{u})
  | setInter (left right : Value.{u})
  | setDiff (left right : Value.{u})
  | subsetEq (left right : Value.{u})
  | powerset (operand : Value.{u})
  | sUnion (operand : Value.{u})
  | cartesian (factors : List Value.{u})
  | function (bound : Value.{u})
  | binderBounds (kind : BinderMap) (bounds : List Value.{u})
  | functionSet (domain range : Value.{u})
  | record (fields : List (String × Value.{u}))
  | recordSet (error : RecordSetError) (fields : List (String × Value.{u}))

abbrev CollectionPolicy := InvalidCollection.{u} → Value.{u}

/-- Fix `invalid` with `policy` across valuations. Set algebra operands and domain,
range and field bounds must decode as sets. A malformed collection invokes `invalid` with its
original operands in source order. Graph operations use `unspecified`, with
the same operand and path policies as the mathematical tagged operations. -/
noncomputable def Policy.collectionOperations (policy : Policy.{u})
    (invalid : CollectionPolicy.{u}) (unspecified : Unspecified.{u} := policy.numeric) :
    CollectionOperations Value.{u} where
  toDataOperations := policy.operations
  setUnion := fun left right =>
    match left.asSet, right.asSet with
    | some s, some t => Value.set (s.union t)
    | _, _ => invalid (.setUnion left right)
  setInter := fun left right =>
    match left.asSet, right.asSet with
    | some s, some t => Value.set (s.inter t)
    | _, _ => invalid (.setInter left right)
  setDiff := fun left right =>
    match left.asSet, right.asSet with
    | some s, some t => Value.set (s.diff t)
    | _, _ => invalid (.setDiff left right)
  subsetEq := fun left right =>
    match left.asSet, right.asSet with
    | some s, some t => Value.ofProp (s.subset t)
    | _, _ => invalid (.subsetEq left right)
  powerset := fun operand =>
    match operand.asSet with
    | some s => Value.set s.powerset
    | none => invalid (.powerset operand)
  sUnion := fun operand =>
    open Classical in
    match operand.asSet with
    | some s =>
      if ∀ member, s.mem member → ∃ t, Value.set t = member then Value.set s.sUnion
      else invalid (.sUnion operand)
    | none => invalid (.sUnion operand)
  function := fun bound body =>
    match bound.asSet with
    | some domain => Value.function (Graph.ofFn domain body)
    | none => invalid (.function bound)
  functionSet := fun domain range =>
    match domain.asSet, range.asSet with
    | some s, some t => Value.set (s.functionSet t)
    | _, _ => invalid (.functionSet domain range)
  record := fun fields =>
    let names := fields.map Prod.fst
    if names.Nodup then
      Value.record names (fun name => (fields.lookup name).getD (invalid (.record fields)))
    else invalid (.record fields)
  recordSet := Value.recordSet (fun error fields => invalid (.recordSet error fields))
  domain := Value.domain unspecified
  apply := Value.apply unspecified
  tuple := Value.tuple
  untuple := Value.untuple
  product := Value.cartesian
  invalidProduct := fun factors => invalid (.cartesian factors)
  invalidBounds := fun kind bounds => invalid (.binderBounds kind bounds)
  string := Value.string
  except := fun root clauses =>
    Value.updateClauses unspecified root (clauses.map fun (keys, replacement) => ⟨keys, replacement⟩)

@[simp] theorem Policy.setUnion_set (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    (s t : SetData.{u}) :
    (policy.collectionOperations invalid).setUnion (.set s) (.set t) = .set (s.union t) := by
  simp [Policy.collectionOperations]

theorem Policy.setUnion_of_asSet_none (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    {left right : Value.{u}} (h : left.asSet = none ∨ right.asSet = none) :
    (policy.collectionOperations invalid).setUnion left right = invalid (.setUnion left right) := by
  rcases h with h | h <;> simp [Policy.collectionOperations, h]

@[simp] theorem Policy.setInter_set (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    (s t : SetData.{u}) :
    (policy.collectionOperations invalid).setInter (.set s) (.set t) = .set (s.inter t) := by
  simp [Policy.collectionOperations]

theorem Policy.setInter_of_asSet_none (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    {left right : Value.{u}} (h : left.asSet = none ∨ right.asSet = none) :
    (policy.collectionOperations invalid).setInter left right = invalid (.setInter left right) := by
  rcases h with h | h <;> simp [Policy.collectionOperations, h]

@[simp] theorem Policy.setDiff_set (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    (s t : SetData.{u}) :
    (policy.collectionOperations invalid).setDiff (.set s) (.set t) = .set (s.diff t) := by
  simp [Policy.collectionOperations]

theorem Policy.setDiff_of_asSet_none (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    {left right : Value.{u}} (h : left.asSet = none ∨ right.asSet = none) :
    (policy.collectionOperations invalid).setDiff left right = invalid (.setDiff left right) := by
  rcases h with h | h <;> simp [Policy.collectionOperations, h]

@[simp] theorem Policy.subsetEq_set (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    (s t : SetData.{u}) :
    (policy.collectionOperations invalid).subsetEq (.set s) (.set t) = Value.ofProp (s.subset t) := by
  simp [Policy.collectionOperations]

theorem Policy.subsetEq_of_asSet_none (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    {left right : Value.{u}} (h : left.asSet = none ∨ right.asSet = none) :
    (policy.collectionOperations invalid).subsetEq left right = invalid (.subsetEq left right) := by
  rcases h with h | h <;> simp [Policy.collectionOperations, h]

@[simp] theorem Policy.powerset_set (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    (s : SetData.{u}) :
    (policy.collectionOperations invalid).powerset (.set s) = .set s.powerset := by
  simp [Policy.collectionOperations]

theorem Policy.powerset_of_asSet_none (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    {operand : Value.{u}} (h : operand.asSet = none) :
    (policy.collectionOperations invalid).powerset operand = invalid (.powerset operand) := by
  simp [Policy.collectionOperations, h]

theorem Policy.sUnion_set (policy : Policy.{u}) (invalid : CollectionPolicy.{u})
    (graph : Unspecified.{u}) (s : SetData.{u})
    (sets : ∀ member, s.mem member → ∃ t, Value.set t = member) :
    (policy.collectionOperations invalid graph).sUnion (.set s) = .set s.sUnion := by
  simp only [Policy.collectionOperations, Value.asSet_set, ite_eq_left sets]

end
end Silmaril.Logic.Temporal.TLA.DataElab.Tagged
