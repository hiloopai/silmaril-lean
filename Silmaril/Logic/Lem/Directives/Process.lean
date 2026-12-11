module

public import Silmaril.Logic.Lem.Directives.Check

/-! # Source-order processing at the boundary with the Lem file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives
open Surface
open Elaboration (Key Check reject)

/-- Recognize syntactic variable candidates. Disambiguating a bare constructor
from a variable requires the linker's pattern namespace. -/
def formal : PatternNode → Option Name
  | .app ⟨x, []⟩ [] => some x
  | .typed p _ | .paren p => formal p.val
  | _ => none

def inlineBinding (env : Resolver) (span : Span) (origin : Origin) (ts : Targets)
    (b : Binding Expr) : Check Update := do
  let rhs := Elaboration.annotate b.annotation b.body
  let (x, ps, e) ← match b.head with
    | .function x ps => pure (x, ps, rhs)
    | .value p =>
      match Elaboration.simple p with
      | some (x, ty) => pure (x, [], Elaboration.annotate ty rhs)
      | none => reject p.span "expected a name in inline binding"
  let i ← resolve env .function ⟨x, []⟩
  let some names := ps.mapM fun p => formal p.val
    | reject span "non-variable inline formal"
  unless ps.length ≤ i.arity ∧ (names.map (·.val)).Nodup do
    reject span "too many or repeated inline formals"
  let mode := if origin == .transform then ValueDef.transform ts b else .inline ts b
  let dst := targets.filter (valueSelected · mode)
  return ⟨span, ⟨.function, i.key⟩, dst,
    .inr (.term ⟨origin, ts == .all, ps, .replacement e⟩)⟩

/-- An ASCII name on a specification is also an alias and applies to all
seven targets, regardless of a class method's availability. -/
def specification (env : Resolver) (x : Name) (ascii : Option String) : Check (List Update) := do
  let some s := ascii | return []
  unless simpleAscii s do reject x.span "invalid specification ASCII name"
  let i ← resolve env .function ⟨x, []⟩
  return [⟨x.span, ⟨.function, i.key⟩, targets, .inl (.ascii s true)⟩]

/-- An instance's resolver must supply the *implementation* identities.
The reference implicitly inlines these methods. -/
def instanceMethod (env : Resolver) (span : Span) : ValueDef → Check Update
  | .plain .all b => inlineBinding env span .instanceMethod .all b
  | _ => reject span "instance methods require unrestricted plain bindings"

/-- Process the directive effects of one declaration in the linker's current
scope. The caller still processes the declaration itself, descends into
modules and publishes source aliases. This function does not mutate scope. -/
def prepare (env : Resolver) (current : Key) (d : Decl) : Check (List Update) := do
  match d.val with
  | .directive decl => return (← directive env current d.span decl).toList
  | .value (.inline ts b) => return [← inlineBinding env d.span .inline ts b]
  | .value (.transform .all b) => return [← inlineBinding env d.span .transform .all b]
  | .value (.transform ..) => reject d.span "lem_transform does not permit target options"
  | .spec x ascii _ => specification env x ascii
  | .classDef _ _ _ methods =>
    return (← methods.mapM fun m => specification env m.name m.ascii).flatten
  | .instanceDef _ _ _ _ methods => methods.mapM (instanceMethod env d.span)
  | .backendModules act ts names =>
    return [⟨d.span, ⟨.mod, current⟩, targets.filter (displayed · ts), .inr (.backend act names)⟩]
  | .value (.plain ..) | .value (.recursive ..) | .types .. | .claim .. | .relations ..
  | .modules .. | .moduleAlias .. | .moduleDef .. => return []

/-- Lem capitalizes the first character of module renames. Use the
same character operation as file names so literal paths reduce in the kernel. -/
def renameSpelling (k : Component) (name : String) : String :=
  if k == .mod then
    match name.toList with
    | [] => ""
    | c :: cs => String.ofList (c.toUpper :: cs)
  else name

def Presentation.update (p : Presentation) (span : Span) (k : Component) :
    Admin → Check Presentation
  | .rename x =>
    if k == .mod && p.renamed.isSome then reject span "duplicate module rename"
    else .ok {p with renamed := some (renameSpelling k x)}
  | .ascii x _ => .ok {p with ascii := some x}
  | .message msg => .ok {p with message := some msg}
  | .termination auto => .ok {p with automatic := some auto}

def Obligations.update (o : Obligations) (span : Span) : Requirement → Check Obligations
  | .term t =>
    if o.term.any (fun old => !old.val.overridable) then reject span "duplicate term representation"
    else .ok {o with term := some ⟨span, t⟩}
  | .typeRep ps rhs => .ok {o with typeRep := some ⟨span, ps, rhs⟩}
  | .sorts ss =>
    if o.sorts.isSome then reject span "duplicate sort annotation"
    else .ok {o with sorts := some ⟨span, ss⟩}
  | .family f => .ok {o with families := o.families.push ⟨span, f⟩}
  | .backend a names => .ok {o with backend := o.backend.push ⟨span, a, names⟩}

def Update.applies (u : Update) (t : Target) (s : Subject) : Bool :=
  u.destinations.contains t && u.subject == s

def Slot.install (t : Target) (s : Subject) (old : Slot) (u : Update) : Check Slot :=
  if u.applies t s then
    match u.effect with
    | .inl a => (fun p => {old with presentation := p}) <$> old.presentation.update u.span s.kind a
    | .inr r => (fun o => {old with obligations := o}) <$> old.obligations.update u.span r
  else .ok old

/-- Replay in source order for one symbol. An incremental linker can call
`Slot.install` on the destinations of each update instead. -/
def collect (t : Target) (s : Subject) (updates : List Update) : Check Slot :=
  updates.foldlM (Slot.install t s) {}

end Silmaril.Logic.Lem.Directives
