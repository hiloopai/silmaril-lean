module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Resolving the types used by a group at its lexical boundary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

def typePaths : Surface.TypeNode → List Key
  | .app p xs => components p :: xs.flatMap (fun x => typePaths x.val)
  | .tuple xs => xs.flatMap (fun x => typePaths x.val)
  | .paren ⟨_, t⟩ => typePaths t
  | .arrow ⟨_, x⟩ ⟨_, y⟩ => typePaths x ++ typePaths y
  | _ => []
decreasing_by
  all_goals first | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; cases x; simp_all; omega) | (simp_wf; omega)

def references (ds : List Surface.TypeDef) : List Key :=
  (ds.flatMap fun d => match d.body with
    | .opaque => []
    | .abbrev x => typePaths x.val
    | .variant cs => cs.flatMap fun c => c.2.flatMap fun x => typePaths x.val
    | .record fs => fs.flatMap fun x => typePaths x.2.val).eraseDups

def declaredAt (ns : Namespace) : Key → Option Key
  | [] => none
  | [x] => ns.symbols.sources.findSome? fun (k, node) => match node with
    | .types ds =>
      if k.getLast? == some x && ds.any (fun d => d.name.val == x) then
        some k else none
    | _ => none
  | x :: y :: xs => (ns.modules.lookup x).bind fun m => declaredAt m (y :: xs)

def typeEntry (ledger : Source.Env) (ns : Namespace) (key : Key) : Option Source.Entry := do
  if let some k := declaredAt ns key then return ← ledger.visible.lookup k
  let c ← ns.typeAt key
  ledger.visible.lookup (c.modulePath ++ [c.name])

/-- Unrelated files contribute to the freshness ledger, never to source visibility. -/
def environment (ledger : Source.Env) (ns : Namespace) (ds : List Surface.TypeDef) : Source.Env :=
  { ledger with visible := Source.Env.initial.visible ++ (references ds).filterMap fun k =>
      (typeEntry ledger ns k).map (k, ·) }

/-- Cover every declaration, including opaque and transparent types.
A checked continuation cannot change a previously allocated alias. -/
def Matches (ledger : Source.Env) {path E ds} (b : Source.Batch path E ds) : Prop :=
  ∀ d ∈ ds,
    let key := path ++ [d.name.val]
    let expected := ledger.visible.lookup key
    expected.isSome ∧ b.scope.visible.lookup key = expected

def availableTypes (s : Scope) (ds : List Surface.TypeDef) : Bool :=
  ds.all (fun d => !(s.builtins ++ ["nat", "bool", "list"] ++ s.typeNames).contains d.name.val)

def publication {path E ds} (_ : Source.Batch path E ds) : Publication where
  types := ds.filterMap fun d => if d.body matches .abbrev _ then none else
    some ((Source.profile d.params).head path d.name.val)
  values := constructorNames ds
  constructors := constructorNames ds
  metadata := fieldNames ds
  typeReservations := ds.filterMap fun d =>
    if d.body matches .abbrev _ then some d.name.val else none

def remember {path E ds} (b : Source.Batch path E ds) (old : Source.Env) : Source.Env :=
  let added := ds.filterMap fun d =>
    let k := path ++ [d.name.val]
    (b.scope.visible.lookup k).map (k, ·)
  { b.env with visible := added ++ old.visible }

end Silmaril.Logic.Lem.Datatype.Adapter
