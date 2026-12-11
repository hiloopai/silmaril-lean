module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Directives.Linker.Plan

/-! # Lexical obligations of class declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Namespace Scope Publication Check reject)

def binding : Surface.DeclNode → Option (Surface.Name × Surface.Expr)
  | .value (.plain _ b) | .value (.inline _ b) | .value (.transform .all b) => Elaboration.bindingRhs b
  | _ => none

/-- The directive resolver accepts a second spelling for a pending local
specification. For example, Set.lem defines (NIN) as `notMember`. -/
def primary (s : Scope) (x : Surface.Name) : String :=
  match Directives.Linker.destination s x with
  | .ok dest => dest.val.2.getD x.val
  | .error _ => x.val

def activeMethods (t : Surface.Target) (ms : List Surface.Method) : List Surface.Method :=
  ms.filter fun m => Elaboration.selected t m.targets

def clearMethods (s : Scope) (ms : List Surface.Method) : Bool :=
  ms.all (fun m => s.available m.name.val && s.validAlias m.name.val m.ascii)

/-- A stored key describes the plain type of this very method in
the namespace preceding the class, with its one rigid parameter. -/
def MethodKey (ns : Namespace) (param : Surface.Param) (ms : List Surface.Method)
    (slot : String × Elaboration.Shape.Binding) : Prop :=
  ∃ x m, param = .ty x ∧ m ∈ ms ∧ ∃ (a : Core.Ty 1) (k : TupleShape.Key a),
    Elaboration.TypeIn ns [x.val] m.ty.val a ∧ Elaboration.Shape.TypeOf ns [x.val] m.ty.val k.val ∧
    slot = (m.name.val, ⟨⟨1, a⟩, k⟩)

def methodKeys (ns : Namespace) (arg : Surface.Param) (ms : List Surface.Method) (fuel : Nat) :
    List {slot // MethodKey ns arg ms slot} :=
  match arg with
  | .ty x => ms.attach.filterMap fun ⟨m, hm⟩ => do
    let ⟨a, ha⟩ ← (Elaboration.lowerTypeIn ns [x.val] fuel m.ty).toOption
    let ⟨key, hk⟩ ← Elaboration.Shape.annotation ns [x.val] fuel m.ty a
    return ⟨_, x, m, rfl, hm, a, key, ha, hk, rfl⟩
  | .length _ => []

/-- A class occupies a type name but introduces no type constructor.
Both spellings of each active method share a single selector. -/
def classNames (s : Scope) (x : String) (ms : List Surface.Method)
    (keys : List (String × Elaboration.Shape.Binding) := []) : Publication where
  schemeKeys := keys
  typeReservations := [x]
  values := ms.map (·.name.val)
  aliases := ms.filterMap fun m => m.ascii.map (fun y => (y, s.key m.name.val))
  metadata := ms.map (fun m => qualifiedTag m.name.val)

def instanceNames (span : Surface.Span) : Publication := { metadata := [factoryName span] }

def signatureNames {ns lookup ty} (x : String) (ascii : Option String)
    (a : Source.SignatureIn ns lookup ty) : Publication where
  metadata := [qualifiedTag x]
  pending := some (x, ascii, ⟨a.sig.params, a.qualified.lower.body⟩)
  schemeKeys := a.shape.toList.map fun z => (x, ⟨a.sig.scheme, z.val⟩)

def definitionNames (x : String) : Publication := { values := [x], metadata := [qualifiedTag x] }

/-- Planning only has source scopes. When available, prefer the type
names exported by the declaring module. Installation independently
checks the proposed lowered signature against the frozen class. -/
def proposedClass (t : Surface.Target) (ns : Namespace) (fuel : Nat) : Source.Lookup := fun path => do
  let xs := Elaboration.components path
  let k ← classKey ns xs
  let origin ← ns.moduleAt xs.dropLast
  let d ← origin.val.symbols.sources.findSome? fun (key, d) =>
    match d with
    | .classDef _ x _ _ => if key == k && key.getLast? == some x.val then some d else none
    | _ => none
  let owner := ((ns.moduleAt k.dropLast).map (·.val)).getD origin.val
  let c ← (Source.readClassIn (ns.overlay owner) fuel k.dropLast ⟨path.root.span, d⟩).toOption
  return targetClass c.val (activeFields t d c.val)

/-- Recover an overload's public scheme only if its dictionary-taking
scheme matches the installed one at the resolved key. -/
def publicQualification (t : Surface.Target) (ns md : Namespace) (key : Elaboration.Key)
    (installed : Core.Scheme) : Option Qualified := do
  let name ← key.getLast?
  let d ← md.symbols.sources.lookup (key.dropLast ++ [qualifiedTag name])
  let scope := ns.overlay md
  let sig ← match d with
    | .classDef .. => do
      let c ← (Source.readClassIn scope 256 key.dropLast ⟨default, d⟩).toOption
      let i ← Source.method? c t name
      let is := activeFields t d c.val
      if properSelection c.val is then
        let dst := restrictClass c.val is
        let j ← (List.finRange dst.methods.length).find? (fun j => sourceField c.val is j == i)
        pure (dst.signature j)
      else pure (c.val.signature i)
    | .spec _ _ s =>
      ((Source.signatureIn scope (proposedClass t scope 256) 256 s).toOption).map
        Source.SignatureIn.qualified
    | _ => none
  guard (installed = sig.lower)
  return sig

/-- An active inline binding can replace a locally defined overload,
including via its declared ASCII spelling. Its canonical entry survives. -/
def replacement (s : Scope) : Surface.DeclNode → Option (Elaboration.Key × Surface.Expr)
  | .value (.inline _ b) => do
    let (x, rhs) ← Elaboration.bindingRhs b
    let k ← s.exports.values.lookup x.val
    let primary ← k.getLast?
    guard (s.key primary == k && s.defined.contains primary && overloaded s.exports [x.val])
    return (k, rhs)
  | _ => none

def alternative (k : Elaboration.Key) : Elaboration.Key :=
  k.dropLast ++ ["#inline:" ++ k.getLastD ""]

def replacementNames (k : Elaboration.Key) : Publication := { subjects := [alternative k] }

/-- Leave ordinary specifications and their bodies to the shared checker.
Unspecialized uses of an overload may need generalization. -/
def handles (s : Scope) (d : Surface.Decl) (fuel : Nat) : Bool :=
  match d.val with
  | .classDef .. | .instanceDef .. => true
  | .spec _ _ ty => !(Source.predicates ty).isEmpty
  | _ => (replacement s d.val).isSome || (binding d.val).any fun (x, rhs) =>
      let y := primary s x
      if (s.pending.lookup y).isSome then
        (s.visible.symbols.sources.lookup (s.key (qualifiedTag y))).isSome
      else !s.defined.contains x.val && implicitUse s.visible fuel rhs == some true

def plan (t : Surface.Target) (s : Scope) (d : Surface.Decl) (fuel : Nat) : Check Publication :=
  match d.val with
  | .classDef _ x arg ms =>
    let active := activeMethods t ms
    if clearMethods s active then
      .ok (classNames s x.val active ((methodKeys s.visible arg active fuel).map Subtype.val))
    else reject d.span "duplicate or invalid method name"
  | .instanceDef .. => .ok (instanceNames d.span)
  | .spec x ascii ty => do
    let a ← Source.signatureIn s.visible (proposedClass t s.visible fuel) fuel ty
    return signatureNames x.val ascii a
  | _ =>
    if let some (k, _) := replacement s d.val then .ok (replacementNames k)
    else match binding d.val with
      | none => reject d.span "unsupported qualified binding"
      | some (x, _) => .ok (definitionNames (primary s x))

end Silmaril.Logic.Lem.Classes.Adapter
