module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Resolving the types used by a group at its lexical boundary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

-- Structural recursion lets prepared and linked field types reduce to the
-- same indexing functions when there are no external type references.
mutual

def typePaths : Surface.TypeNode → List Key
  | .app p xs => components p :: argumentPaths xs
  | .tuple xs => argumentPaths xs
  | .paren ⟨_, t⟩ => typePaths t
  | .arrow ⟨_, x⟩ ⟨_, y⟩ => typePaths x ++ typePaths y
  | _ => []

def argumentPaths : List Surface.Ty → List Key
  | [] => []
  | ⟨_, x⟩ :: xs => typePaths x ++ argumentPaths xs

end

theorem argumentPaths_eq (xs : List Surface.Ty) :
    argumentPaths xs = xs.flatMap (fun x => typePaths x.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [argumentPaths, ih]

def references (ds : List Surface.TypeDef) : List Key :=
  (ds.flatMap fun d => match d.body with
    | .opaque => []
    | .abbrev x => typePaths x.val
    | .variant cs => cs.flatMap fun c => c.2.flatMap fun x => typePaths x.val
    | .record fs => fs.flatMap fun x => typePaths x.2.val).eraseDups

/-- Frozen bindings follow the linker's lexical shadowing. Built-in
heads without a binding get their parameter order from the external table. -/
def typeEntry (ledger : Source.Env) (ns : Namespace) (key : Key) : Option Source.Entry := do
  if let some e := ns.typeBindingAt key then return e
  let c ← ns.typeAt key
  ledger.visible.lookup (c.modulePath ++ [c.name])

/-- Unrelated files contribute to the freshness ledger, never to source visibility. -/
def environment (ledger : Source.Env) (ns : Namespace) (ds : List Surface.TypeDef) : Source.Env :=
  let localTypes := (references ds).filterMap fun k => (typeEntry ledger ns k).map (k, ·)
  { ledger with visible := localTypes ++ Source.Env.initial.visible }

/-- Cover every declaration, including opaque and transparent types.
A checked continuation cannot change a previously allocated alias. -/
def BindingsMatch (ledger scope : Source.Env) (path : Key) (ds : List Surface.TypeDef) : Prop :=
  ∀ d ∈ ds,
    let key := path ++ [d.name.val]
    let expected := ledger.visible.lookup key
    expected.isSome ∧ scope.visible.lookup key = expected

instance (ledger scope : Source.Env) (path : Key) (ds : List Surface.TypeDef) :
    Decidable (BindingsMatch ledger scope path ds) := by unfold BindingsMatch; infer_instance

def Matches (ledger : Source.Env) {path E ds} (b : Source.Batch path E ds) : Prop :=
  BindingsMatch ledger b.scope path ds

def availableTypes (s : Scope) (ds : List Surface.TypeDef) : Bool :=
  ds.all (fun d => !(s.builtins ++ ["bool", "list"] ++ s.typeNames).contains d.name.val)

def publishKeys {α β : Type} (keys : List α) (f : α → Option β) : List (α × β) :=
  keys.filterMap fun k => (f k).map (k, ·)

/-- Ground signatures need the same mixed argument order as field types.
Other built-ins already have an unambiguous ordinary arity. -/
def Prepared.mixedBuiltins (P : Prepared) : List (String × Source.Entry) :=
  let heads := P.builtins.filter (fun c => c.numArity != 0)
  publishKeys (heads.map (·.name)) fun x => P.ledger.visible.lookup [x]

namespace Member

/-- The original annotation in the exact datatype scope, before
specializing any lengths or ordinary type parameters. -/
def FieldOf (E : Source.Env) (p : Source.Profile) (t : Surface.Ty) (k : p.Ty) : Prop :=
  Source.KeyOf E p t.val k ∧ Source.Forms E p t.val (.ty (TupleShape.Symbolic.lower k))

def field (E : Source.Env) (p : Source.Profile) (t : Surface.Ty) :
    Option {x // FieldOf E p t x} := do
  let ⟨a, formed⟩ ← (Source.lowerType E p t).toOption
  let ⟨saved, h⟩ ← (Source.freeze t a formed).toOption
  let ⟨k, hk⟩ ← (Source.Entry.mk p a saved).grouping
  return ⟨k.val, h.original hk, k.property.2.symm ▸ formed⟩

/-- Selectors have one field. Constructors consume their fields
in the order of the source declarations. -/
def entries (selector : Bool) (d : Surface.TypeDef) : List (Surface.Name × List Surface.Ty) :=
  match selector, d.body with
  | true, .record fs => fs.map fun (name, t) => (name, [t])
  | false, .variant cs => cs
  | _, _ => []

def arrow (selector : Bool) (path : Key) (d : Surface.TypeDef)
    (fields : List (Source.profile d.params).Ty) :=
  let self := ((Source.profile d.params).nominal path d.name.val).body
  fields.foldr (if selector then fun x a => Numeric.Ty.arr a x else Numeric.Ty.arr) self

def freeze (c : TypeCtor) (k : Numeric.Ty c.arity c.numArity) (h : TupleShape.Symbolic.Valid k) :
    Shape.IndexedMember :=
  ⟨c, TupleShape.Symbolic.lower k, k, h, rfl⟩

def Declared (selector : Bool) (path : Key) (E : Source.Env) (d : Surface.TypeDef)
    (ts : List Surface.Ty) (b : Shape.IndexedMember) : Prop :=
  let p := Source.profile d.params
  ∃ ks : Fin ts.length → p.Ty, (∀ i, FieldOf E p (ts.get i) (ks i)) ∧
    ∃ h, b = freeze (p.head path d.name.val) (arrow selector path d (List.ofFn ks)) h

def binding (selector : Bool) (path : Key) (E : Source.Env) (d : Surface.TypeDef)
    (ts : List Surface.Ty) : Option {b // Declared selector path E d ts b} := do
  let p := Source.profile d.params
  let xs ← (Source.collect fun i : Fin ts.length =>
    (field E p (ts.get i)).elim (reject d.name.span "unknown field grouping") Except.ok).toOption
  let ks := fun i => (xs i).val
  let k := arrow selector path d (List.ofFn ks)
  if h : TupleShape.Symbolic.Valid k then
    return ⟨freeze (p.head path d.name.val) k h, ks, fun i => (xs i).property, h, rfl⟩
  else none

/-- Preserve the original parent, lexical environment, label and ordered
argument annotations for both ordinary and indexed declarations. -/
def SourceOf (indexed selector : Bool) (path : Key) (E : Source.Env) (ds : List Surface.TypeDef)
    (v : String × Shape.IndexedMember) : Prop :=
  ∃ d ∈ ds, (Source.profile d.params).lengths.isEmpty = !indexed ∧
    ∃ name ts, (name, ts) ∈ entries selector d ∧ name.val = v.1 ∧ Declared selector path E d ts v.2

def checked (indexed selector : Bool) (path : Key) (E : Source.Env) (ds : List Surface.TypeDef) :
    List {v // SourceOf indexed selector path E ds v} :=
  ds.attach.flatMap fun d =>
    if size : (Source.profile d.val.params).lengths.isEmpty = !indexed then
      (entries selector d.val).attach.filterMap fun e => do
        -- Ordinary nullary and parameter-only constructors already
        -- have unique scheme keys. Avoid elaborating them again.
        guard (indexed || selector || e.val.2.any (fun t => !(t.val matches .var _)))
        let b ← binding selector path E d.val e.val.2
        return ⟨(e.val.1.val, b.val), d.val, d.property, size, e.val.1, e.val.2, e.property, rfl, b.property⟩
    else []

def indexed (selector : Bool) (path : Key) (E : Source.Env) (ds : List Surface.TypeDef) :=
  (checked true selector path E ds).map Subtype.val

theorem indexed_origin {selector path E ds v} (h : v ∈ indexed selector path E ds) :
    SourceOf true selector path E ds v := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  exact b.property

/-- The ordinary specialization has an empty size environment. -/
def Origin (selector : Bool) (path : Key) (E : Source.Env) (ds : List Surface.TypeDef)
    (v : String × Shape.Binding) : Prop :=
  ∃ b, SourceOf false selector path E ds (v.1, b) ∧ v.2 = b.specialize anchor

def bindings (selector : Bool) (path : Key) (E : Source.Env) (ds : List Surface.TypeDef) :=
  let ordinary := (checked false selector path E ds).map fun v => (v.val.1, v.val.2.specialize anchor)
  ordinary.filter fun v => selector || !TupleShape.clear v.2.scheme.body

theorem bindings_origin {selector path E ds v} (h : v ∈ bindings selector path E ds) :
    Origin selector path E ds v := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨b.val.2, b.property, rfl⟩

end Member

def typePublication (path : Key) (scope : Source.Env) (ds : List Surface.TypeDef)
    (values families : List String) : Publication where
  types := ds.filterMap fun d => if d.body matches .abbrev _ then none else
    some ((Source.profile d.params).head path d.name.val)
  typeBindings := publishKeys (ds.map (·.name.val)) fun x => scope.visible.lookup (path ++ [x])
  values
  families
  constructors := constructorNames ds
  metadata := fieldNames ds
  schemeKeys := (Member.bindings false path scope ds).filter (values.contains ·.1)
  fieldKeys := Member.bindings true path scope ds
  indexedFields := Member.indexed true path scope ds
  indexedConstructors := (Member.indexed false path scope ds).filter (families.contains ·.1)

theorem indexed_selector_origin {path scope ds values families v}
    (h : v ∈ (typePublication path scope ds values families).indexedFields) :
    Member.SourceOf true true path scope ds v :=
  Member.indexed_origin h

theorem indexed_constructor_origin {path scope ds values families v}
    (h : v ∈ (typePublication path scope ds values families).indexedConstructors) :
    Member.SourceOf true false path scope ds v :=
  Member.indexed_origin (List.mem_filter.mp h).1

theorem selector_origin {path scope ds values families v}
    (h : v ∈ (typePublication path scope ds values families).fieldKeys) :
    Member.Origin true path scope ds v :=
  Member.bindings_origin h

theorem constructor_origin {path scope ds values families v}
    (h : v ∈ (typePublication path scope ds values families).schemeKeys) :
    Member.Origin false path scope ds v :=
  Member.bindings_origin (List.mem_filter.mp h).1

def publication {path E ds} (b : Source.Batch path E ds) : Publication :=
  typePublication path b.scope ds
    (if (schema b).header.lengths = 0 then constructorNames ds else [])
    (if (schema b).header.lengths = 0 then [] else constructorNames ds)

/-- Partition constructor exports at the individual parent's length arity. -/
def indexedPublication {path E ds} (b : Indexed.Batch path E ds) : Publication :=
  let (ordinary, sized) := ds.partition fun d => (Source.profile d.params).lengths.isEmpty
  typePublication path b.scope ds (constructorNames ordinary) (constructorNames sized)

def remember {path E ds} (b : Source.Batch path E ds) (old : Source.Env) : Source.Env :=
  let added := (publication b).typeBindings.map fun (x, e) => (path ++ [x], e)
  { b.env with visible := added ++ old.visible }

def rememberIndexed {path E ds} (b : Indexed.Batch path E ds) (old : Source.Env) : Source.Env :=
  let added := (indexedPublication b).typeBindings.map fun (x, e) => (path ++ [x], e)
  { b.env with visible := added ++ old.visible }

end Silmaril.Logic.Lem.Datatype.Adapter
