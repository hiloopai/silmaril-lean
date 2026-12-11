module

public import Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
public import Silmaril.Logic.Lem.Datatype.Source.Check

/-! # Checking datatype headers and fields without installing a model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
open Core Elaboration
open Datatype.Source (profile)

instance {sel path E d ts} (m : Member sel path E d ts) (p x) : Decidable (m.published p x) := by
  unfold Member.published
  infer_instance

instance (d : Surface.TypeDef) : Decidable (wellFormed d) := by
  unfold wellFormed
  split <;> infer_instance

/-- Recheck even the clear keys that `typePublication` omits. -/
def member? (sel : Bool) (path : Key) (E : Datatype.Source.Env) (d : Surface.TypeDef)
    (ts : List Surface.Ty) (pub : Publication) (key : String) :
    Option {m : Member sel path E d ts // m.published pub key} := do
  let args ← (Datatype.Source.collect fun i : Fin ts.length =>
    (Datatype.Adapter.Member.field E (profile d.params) (ts.get i)).elim
      (reject d.name.span "unknown field type") Except.ok).toOption
  let keys := fun i => (args i).val
  if valid : TupleShape.Symbolic.Valid (Datatype.Adapter.Member.arrow sel path d (List.ofFn keys)) then
    let m := Member.mk keys (fun i => (args i).property) valid
    if seen : m.published pub key then some ⟨m, seen⟩ else none
  else none

local instance (g : Store) (k : Key) : Decidable (g.Vacant k) := by unfold Store.Vacant; infer_instance

def read? (g : Store) (s : Scope) (ds : List Surface.TypeDef) : Option (Group g s ds) := do
  let .isTrue ok := (inferInstance : Decidable (ds.isEmpty = false ∧ Datatype.Adapter.availableTypes s ds ∧
    (∀ d ∈ ds, wellFormed d) ∧ ∀ x ∈ Datatype.Adapter.constructorNames ds, g.Vacant (s.key x)))
    | none
  let ⟨scope, decl⟩ ← (Datatype.Source.declareAll s.path (environment s ds) ds).toOption
  let pub := publication s scope ds
  let c (d : Surface.TypeDef) (i : Fin (ctors d).length) :=
    member? false s.path scope d ((ctors d).get i).2 pub ((ctors d).get i).1.val
  let f (d : Surface.TypeDef) (i : Fin (fields d).length) :=
    member? true s.path scope d [((fields d).get i).2] pub ((fields d).get i).1.val
  let .isTrue hc := (inferInstance : Decidable (∀ d ∈ ds, ∀ i, (c d i).isSome)) | none
  let .isTrue hf := (inferInstance : Decidable (∀ d ∈ ds, ∀ i, (f d i).isSome)) | none
  let ctor (d : {d // d ∈ ds}) i := (c d i).get (hc _ d.property i)
  let field (d : {d // d ∈ ds}) i := (f d i).get (hf _ d.property i)
  return ⟨scope, by simpa using ok.1, ok.2.1, ok.2.2.1, decl, fun d i => (ctor d i).val, fun d i => (field d i).val,
    fun d i => (ctor d i).property, fun d i => (field d i).property, ok.2.2.2⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
