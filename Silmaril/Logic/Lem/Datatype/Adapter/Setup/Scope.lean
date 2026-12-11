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

def typePublication (path : Key) (scope : Source.Env) (ds : List Surface.TypeDef)
    (values families : List String) : Publication where
  types := ds.filterMap fun d => if d.body matches .abbrev _ then none else
    some ((Source.profile d.params).head path d.name.val)
  typeBindings := publishKeys (ds.map (·.name.val)) fun x => scope.visible.lookup (path ++ [x])
  values
  families
  constructors := constructorNames ds
  metadata := fieldNames ds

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
