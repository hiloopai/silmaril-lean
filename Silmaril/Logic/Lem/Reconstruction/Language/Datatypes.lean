module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Scope
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Scope

/-! # Type groups before carrier allocation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
open Core Elaboration
open Datatype.Source (profile)

variable {g : Store} {s : Scope} {ds : List Surface.TypeDef} {path : Key}
  {E : Datatype.Source.Env} {d : Surface.TypeDef} {xs : List Surface.Ty} {selector : Bool}

/-- Frozen entries have priority. The only fallback is the nominal
profile of an ordinary head already visible at a referenced spelling.
Mixed heads need their declared order of parameters. -/
def ledger (s : Scope) (ds : List Surface.TypeDef) : Datatype.Source.Env where
  visible := (Datatype.Adapter.references ds).filterMap fun key => do
    let c ← s.visible.typeAt key
    guard (c.numArity == 0)
    let p : Datatype.Source.Profile := ⟨List.replicate c.arity .ty, inferredNames c.arity, []⟩
    return (c.modulePath ++ [c.name], p.nominal c.modulePath c.name)
  heads := []
  fields := (s.exports.symbols.fieldKeys.map Prod.fst ++ s.exports.symbols.indexedFields.map Prod.fst).eraseDups

def environment (s : Scope) (ds : List Surface.TypeDef) : Datatype.Source.Env :=
  Datatype.Adapter.environment (ledger s ds) s.visible ds

def publication (s : Scope) (E : Datatype.Source.Env) (ds : List Surface.TypeDef) : Publication :=
  let (plain, sized) := ds.partition fun d => (profile d.params).lengths.isEmpty
  Datatype.Adapter.typePublication s.path E ds (Datatype.Adapter.constructorNames plain)
    (Datatype.Adapter.constructorNames sized)

abbrev ctors (d : Surface.TypeDef) := Datatype.Adapter.Member.entries false d

def fields (d : Surface.TypeDef) : List (Surface.Name × Surface.Ty) :=
  match d.body with
  | .record fs => fs
  | .variant _ | .abbrev _ | .opaque => []

def wellFormed (d : Surface.TypeDef) : Prop :=
  d.name.val ≠ "#tuple" ∧ match d.body with
  | .variant cs => cs ≠ []
  | .record fs => fs ≠ []
  | .opaque | .abbrev _ => True

abbrev head (path : Key) (d : Surface.TypeDef) :=
  (profile d.params).head path d.name.val

/-- The data of `Datatype.Adapter.Member.Declared`, including fields
whose grouping is unique and thus omitted from the publication keys. -/
structure Member (selector : Bool) (path : Key) (E : Datatype.Source.Env)
    (d : Surface.TypeDef) (xs : List Surface.Ty) where
  args : Fin xs.length → (profile d.params).Ty
  formed : ∀ i, Datatype.Adapter.Member.FieldOf E (profile d.params) (xs.get i) (args i)
  valid : TupleShape.Symbolic.Valid (Datatype.Adapter.Member.arrow selector path d (List.ofFn args))

def Member.binding (m : Member selector path E d xs) : Shape.IndexedMember :=
  Datatype.Adapter.Member.freeze (head path d) (Datatype.Adapter.Member.arrow selector path d (List.ofFn m.args)) m.valid

theorem Member.declared (m : Member selector path E d xs) :
    Datatype.Adapter.Member.Declared selector path E d xs m.binding :=
  ⟨m.args, m.formed, m.valid, rfl⟩

def Member.signature (m : Member false path E d xs) : Numeric.Class.Qualified :=
  ⟨⟨⟨(profile d.params).types, (profile d.params).lengths⟩, ⟨[], m.binding.body⟩⟩, []⟩

def Member.published (m : Member selector path E d xs) (pub : Publication) (x : String) : Prop :=
  if (profile d.params).lengths.isEmpty then
    let b := m.binding.specialize Datatype.Adapter.anchor
    if selector then pub.fieldKeys.lookup x = some b
    else pub.schemeKeys.lookup x = some b ∨ pub.schemeKeys.lookup x = none ∧ TupleShape.clear b.scheme.body
  else (if selector then pub.indexedFields else pub.indexedConstructors).lookup x = some m.binding

/-- No classification of recursive positions, inhabitant, interpretation
or witness to the termination of a fold is needed. -/
structure Group (g : Store) (s : Scope) (ds : List Surface.TypeDef) where
  scope : Datatype.Source.Env
  nonempty : ds ≠ []
  available : Datatype.Adapter.availableTypes s ds
  valid : ∀ d ∈ ds, wellFormed d
  declared : Datatype.Source.DeclaresAll s.path (environment s ds) ds scope
  ctor (d : {d // d ∈ ds}) (i : Fin (ctors d).length) :
    Member false s.path scope d ((ctors d).get i).2
  field (d : {d // d ∈ ds}) (i : Fin (fields d).length) :
    Member true s.path scope d [((fields d).get i).2]
  ctorsShown : ∀ d i, (ctor d i).published (publication s scope ds) ((ctors d).get i).1.val
  fieldsShown : ∀ d i, (field d i).published (publication s scope ds) ((fields d).get i).1.val
  fresh : ∀ x ∈ Datatype.Adapter.constructorNames ds, g.Vacant (s.key x)

namespace Group
variable (a : Group g s ds)

def pub : Publication := publication s a.scope ds

def signatures : List (Key × Numeric.Class.Qualified) :=
  ds.attach.flatMap fun (d : {d // d ∈ ds}) => List.ofFn fun i => (s.key ((ctors d).get i).1.val, (a.ctor d i).signature)

/-- A constructor is exported once. Record labels use the distinct
selector tables of `pub`, never the ordinary value namespace. -/
def publish : Store :=
  let (plain, sized) := a.signatures.partition fun row => row.2.plain.params.sizes.isEmpty
  { g with
    values := plain.map (fun (k, q) => (k, ⟨_, q.plain.scheme.body.erase Datatype.Adapter.anchor⟩)) ++ g.values
    numeric := sized.map (fun (k, q) => .signature k q) ++ g.numeric }

end Group
end Silmaril.Logic.Lem.Reconstruction.Language.Datatypes
