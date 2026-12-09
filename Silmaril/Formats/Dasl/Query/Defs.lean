module

public import Silmaril.Formats.Dasl.Defs

/-! A small, typed query language for abstract DASL values.

The query operation is intentionally independent of JSON source syntax and wire
codecs. A dictionary field is addressed by its decoded string key. Lists use
zero-based natural indices. `each` supplies the useful jq-style fan-out
primitive while the other operations remain single-result and preserve the
distinction between a missing value and a present `null`.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.Query

inductive Step where
  | field (name : String)
  | index (index : Nat)
  deriving DecidableEq, Repr

abbrev Path := List Step

def field? : Value → String → Option Value
  | .dict keys values, name =>
      if h : name ∈ keys then some (values ⟨name, h⟩) else none
  | _, _ => none

def index? : Value → Nat → Option Value
  | .list length values, index =>
      if h : index < length then some (values ⟨index, h⟩) else none
  | _, _ => none

def step? : Value → Step → Option Value
  | value, .field name => field? value name
  | value, .index index => index? value index

class Accessor (α : Type) where
  step : α → Step → Option α

instance : Accessor Value := ⟨step?⟩

def follow {α : Type} [Accessor α] : α → Path → Option α
  | value, [] => some value
  | value, step :: rest => (Accessor.step value step).bind (follow · rest)

def lookup : Value → Path → Option Value := follow

def children : Value → List Value
  | .list length values => (List.finRange length).map values
  | _ => []

structure QueryPlan (Input Output : Type) where
  run : Input → Option Output

namespace QueryOps

def id {α : Type} : QueryPlan α α := ⟨some⟩

def field (name : String) : QueryPlan Value Value := ⟨fun value => field? value name⟩

def index (index : Nat) : QueryPlan Value Value := ⟨fun value => index? value index⟩

def path (path : Path) : QueryPlan Value Value := ⟨fun value => lookup value path⟩

def followPath {α : Type} [Accessor α] (path : Path) : QueryPlan α α :=
  ⟨fun value => follow value path⟩

def compose {α β γ : Type} (first : QueryPlan α β) (second : QueryPlan β γ) : QueryPlan α γ :=
  ⟨fun input => (first.run input).bind second.run⟩

def orElse {α β : Type} (first second : QueryPlan α β) : QueryPlan α β :=
  ⟨fun input => (first.run input).orElse (fun _ => second.run input)⟩

def each : QueryPlan Value (List Value) := ⟨some ∘ children⟩

def mapEach (query : QueryPlan Value Value) : QueryPlan Value (List Value) :=
  ⟨fun value => (children value).mapM query.run⟩

def values : QueryPlan Value (List Value) := ⟨fun value => some [value]⟩

end QueryOps

theorem field?_dict {keys : Finset String} {values : ↥keys → Value}
    {name : String} (h : name ∈ keys) : field? (.dict keys values) name = some (values ⟨name, h⟩) := by
  simp [field?, h]

theorem field?_missing {keys : Finset String} {values : ↥keys → Value}
    {name : String} (h : name ∉ keys) : field? (.dict keys values) name = none := by
  simp [field?, h]

theorem index?_list {length : Nat} {values : Fin length → Value}
    {index : Nat} (h : index < length) : index? (.list length values) index = some (values ⟨index, h⟩) := by
  simp [index?, h]

theorem index?_out_of_bounds {length index : Nat} {values : Fin length → Value}
    (h : ¬ index < length) : index? (.list length values) index = none := by
  simp [index?, h]

theorem lookup_nil (value : Value) : lookup value [] = some value := by simp [lookup, follow]

theorem lookup_cons (value : Value) (step : Step) (path : Path) :
    lookup value (step :: path) = (step? value step).bind (lookup · path) := by
  simp [lookup, follow, Accessor.step]

theorem follow_nil {α : Type} [Accessor α] (value : α) : follow value [] = some value := rfl

theorem follow_cons {α : Type} [Accessor α] (value : α) (step : Step) (path : Path) :
    follow value (step :: path) = (Accessor.step value step).bind (follow · path) := rfl

theorem QueryPlan.run_compose {α β γ : Type} (first : QueryPlan α β) (second : QueryPlan β γ)
    (input : α) : (QueryOps.compose first second).run input = (first.run input).bind second.run := rfl

theorem QueryPlan.path_run (value : Value) (path : Path) :
    (QueryOps.path path).run value = lookup value path := rfl

end Silmaril.Formats.Dasl.Query

end
