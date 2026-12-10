module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch

/-! # Lexical obligations of class declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Namespace Scope Publication Check reject)

def binding : Surface.DeclNode → Option (Surface.Name × Surface.Expr)
  | .value (.plain _ b) | .value (.inline _ b) => Elaboration.bindingRhs b
  | _ => none

def activeMethods (t : Surface.Target) (ms : List Surface.Method) : List Surface.Method :=
  ms.filter fun m => Elaboration.selected t m.targets

def clearMethods (s : Scope) (ms : List Surface.Method) : Bool :=
  ms.all (fun m => s.available m.name.val && s.validAlias m.name.val m.ascii)

/-- A class occupies a type name but introduces no type constructor.
Both spellings of each active method share a single selector. -/
def classNames (s : Scope) (x : String) (ms : List Surface.Method) : Publication where
  typeReservations := [x]
  values := ms.map (·.name.val)
  aliases := ms.filterMap fun m => m.ascii.map (fun y => (y, s.key m.name.val))
  metadata := ms.map (fun m => qualifiedTag m.name.val)

def instanceNames (span : Surface.Span) : Publication := { metadata := [factoryName span] }

def signatureNames {ns lookup ty} (x : String) (ascii : Option String)
    (a : Source.SignatureIn ns lookup ty) : Publication where
  metadata := [qualifiedTag x]
  pending := some (x, ascii, ⟨a.sig.params, a.qualified.lower.body⟩)

def definitionNames (x : String) : Publication := { values := [x], metadata := [qualifiedTag x] }

/-- Planning only has source scopes. When available, prefer the type
names exported by the declaring module. Installation independently
checks the proposed lowered signature against the frozen class. -/
def proposedClass (ns : Namespace) (fuel : Nat) : Source.Lookup := fun path => do
  let xs := Elaboration.components path
  let k ← classKey ns xs
  let origin ← ns.moduleAt xs.dropLast
  let d ← origin.val.symbols.sources.findSome? fun (key, d) =>
    match d with
    | .classDef _ x _ _ => if key == k && key.getLast? == some x.val then some d else none
    | _ => none
  let owner := ((ns.moduleAt k.dropLast).map (·.val)).getD origin.val
  let c ← (Source.readClassIn (ns.overlay owner) fuel k.dropLast ⟨path.root.span, d⟩).toOption
  return c.val

/-- Leave ordinary specifications and their bodies to the shared checker.
Unspecialized uses of an overload may need generalization. -/
def handles (s : Scope) (d : Surface.Decl) (fuel : Nat) : Bool :=
  match d.val with
  | .classDef .. | .instanceDef .. => true
  | .spec _ _ ty => !(Source.predicates ty).isEmpty
  | _ => (binding d.val).any fun (x, rhs) =>
      if (s.pending.lookup x.val).isSome then
        (s.visible.symbols.sources.lookup (s.key (qualifiedTag x.val))).isSome
      else !s.defined.contains x.val && implicitUse s.visible fuel rhs == some true

def plan (t : Surface.Target) (s : Scope) (d : Surface.Decl) (fuel : Nat) : Check Publication :=
  match d.val with
  | .classDef _ x _ ms =>
    let active := activeMethods t ms
    if clearMethods s active then .ok (classNames s x.val active)
    else reject d.span "duplicate or invalid method name"
  | .instanceDef .. => .ok (instanceNames d.span)
  | .spec x ascii ty => do
    let a ← Source.signatureIn s.visible (proposedClass s.visible fuel) fuel ty
    return signatureNames x.val ascii a
  | _ => match binding d.val with
    | none => reject d.span "unsupported qualified binding"
    | some (x, _) => .ok (definitionNames x.val)

end Silmaril.Logic.Lem.Classes.Adapter
