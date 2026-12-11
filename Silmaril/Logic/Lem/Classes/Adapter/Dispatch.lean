module

public import Silmaril.Logic.Lem.Classes.Adapter.Context
public import Silmaril.Logic.Lem.Elaboration.Resolve.Restriction.Defs

/-! # Class names, active methods and overload dispatch in a Lem scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Namespace Key)

/-- Only the class parameter ranges over types. A class name is never
introduced as a Core type constructor. -/
def classKey (ns : Namespace) : Key → Option Key
  | [] => none
  | [x] => ns.symbols.typeReservations.lookup x
  | x :: y :: xs => (ns.modules.lookup x).bind (fun m => classKey m (y :: xs))

mutual

/-- Search only namespaces reachable from the current file. Structural
recursion keeps global-name dispatch reducible in the kernel. -/
def hasMetadata (k : Key) : Namespace → Bool
  | .table _ _ mods info => (info.sources.lookup k).isSome || hasMetadata.modules k mods

def hasMetadata.modules (k : Key) : List (String × Namespace) → Bool
  | [] => false
  | (_, m) :: rest => hasMetadata k m || hasMetadata.modules k rest

end

/-- An import need not be opened to make its instances available. -/
theorem hasMetadata_table (k path : Key) (vs : List (String × Key))
    (mods : List (String × Namespace)) (info : Elaboration.Symbols) :
    hasMetadata k (.table path vs mods info) =
      ((info.sources.lookup k).isSome || mods.any fun m => hasMetadata k m.2) := by
  have same : hasMetadata.modules k mods = mods.any (fun m => hasMetadata k m.2) := by
    induction mods with | nil => rfl | cons m ms ih => cases m; simp [hasMetadata.modules, ih]
  rw [hasMetadata, same]

-- Kernel conversion follows an unopened import without inspecting the declaration.
example (d : Surface.DeclNode) :
    let a := Namespace.table ["A"] [] [] {sources := [(["A", "x"], d)]}
    let ns := Namespace.mk [] [] [("A", a)]
    hasMetadata ["A", "x"] ns = true ∧ hasMetadata ["A.x"] ns = false := ⟨rfl, rfl⟩

def lookupClass (ns : Namespace) (cs : List Class) : Source.Lookup := fun path => do
  let k ← classKey ns (Elaboration.components path)
  cs.find? (fun c => c.path == k)

/-- Factory identities are private. The declaration offset distinguishes
even overlapping instances of the same class in one file. -/
def factoryName (span : Surface.Span) : String := "#instance:" ++ toString span.start.offset

def activeFields (target : Surface.Target) (d : Surface.DeclNode) (c : Class) : List c.Field :=
  (List.finRange c.methods.length).filter fun i => Source.visible d target (c.methods.get i).1 i.val

/-- These keys exist only in the checking view of an inactive field.
They have no publication or runtime symbol. -/
def inactiveKey (c : Class) (i : c.Field) : Key := "#inactive" :: c.path ++ [(c.methods.get i).1]

mutual

def Context.inactiveScope (ctx : Context) : Namespace → Namespace
  | .table path vs mods info =>
    let hidden := ctx.inactive.flatMap fun (k, ⟨c, i⟩) =>
      match info.sources.lookup c.path with
      | some (.classDef _ _ _ ms) =>
        match ms[i.val]? with
        | some m => (m.name.val :: m.ascii.toList).map fun x => (x, k)
        | none => []
      | _ => []
    .table path (vs ++ hidden) (ctx.inactiveModules mods) info

def Context.inactiveModules (ctx : Context) : List (String × Namespace) → List (String × Namespace)
  | [] => []
  | (x, ns) :: ms => (x, ctx.inactiveScope ns) :: ctx.inactiveModules ms

end

def Context.fieldScope (ctx : Context) (ns : Namespace) (c : Class) (i : c.Field) : Namespace :=
  if (ctx.inactive.lookup (inactiveKey c i)).isSome then ctx.inactiveScope ns else ns

def Context.fieldView (ctx : Context) (w : Elaboration.World) (c : Class) (i : c.Field) : Elaboration.World :=
  let hidden := (ctx.inactive.lookup (inactiveKey c i)).isSome
  Link.view w fun k =>
    if hidden then
      match ctx.inactive.lookup k with
      | some ⟨d, j⟩ => some ⟨_, .method d j⟩
      | none => ctx.names w k
    else ctx.names w k

def qualifiedTag (name : String) := "#qualified:" ++ name

/-- Reserve both primary and alternate spellings by their canonical
subject. Looking up qualified spellings follows the ordinary precedence
of local values over module prefixes. -/
def overloaded (ns : Namespace) (xs : Key) : Bool :=
  ((ns.resolve default xs).toOption).any fun k =>
    hasMetadata (k.val.dropLast ++ [qualifiedTag (k.val.getLast?.getD "")]) ns

def reserved (ns : Namespace) : Surface.ExprNode → Bool
  | .ident p => overloaded ns (Elaboration.components p)
  | _ => false

/-- For a scheme proposal, a single function arm exposes a formal just
like a lambda. The original arm still goes through the pattern checker. -/
def proposalHead : Surface.Expr → Surface.Expr
  | ⟨span, .cases none [(p, body)]⟩ => ⟨span, .lambda [p] body⟩
  | e => e

/-- Split flat tuple formals for the ordinary inference engine. The
mixed rule checks the original patterns using the shared checker. -/
def formalGroup (p : Surface.Pattern) : Option (List Surface.Pattern) := do
  let xs := match p.val with
    | .tuple xs => xs
    | .paren ⟨_, .tuple xs⟩ => xs
    | _ => [p]
  guard (!xs.isEmpty && xs.all fun x => (Elaboration.simple x).any fun arg => arg.2.isNone)
  return xs

/-- A partial domain constrains the joint problem even without a method
use. Leave ordinary annotations and non-variable patterns alone. -/
def partialFormal (p : Surface.Pattern) : Bool :=
  ((Elaboration.simple p).bind Prod.snd).any Elaboration.PartialDomain.hasHoles

/-- Leave record, vector, numeric and rigidly annotated patterns to the
policies that read their fields, lengths or type parameters. -/
def patternProposal : Nat → Surface.Pattern → Bool
  | 0, _ => false
  | k+1, p =>
    match p.val with
    | .wild | .lit (.bool _) | .lit .unit | .lit (.bit ..) | .lit (.char ..) | .lit (.str ..) => true
    | .paren p | .alias p _ => patternProposal k p
    | .tuple ps | .list ps | .app _ ps => ps.all (patternProposal k)
    | .typed .. => partialFormal p || (formalGroup p).isSome
    | .cons p q => patternProposal k p && patternProposal k q
    | _ => false

/-- The fixed class label of set construction in the Lem typechecker. -/
def setTypeKey : Key := ["Basic_classes", "SetType"]

/-- The selected carrier may have no fields. Use its registered descriptor
even if the local spelling of the class has since been shadowed. -/
def Context.setType? (ctx : Context) : Option Class :=
  (ctx.erased.find? (·.path == setTypeKey)).map emptyClass <|>
    ctx.methods.findSome? fun (_, ⟨c, _⟩) => if c.path == setTypeKey then some c else none

/-- Plan implicit generalization of partial formals or definitions that
may need dictionaries. The shared resolver checks the actual occurrences
and all shadowing at installation time. Other forms stay with the linker. -/
def implicitUseIn (ns : Namespace) (nested : Bool) : Nat → Surface.Expr → Option Bool
  | 0, _ => none
  | n+1, t =>
    let go := implicitUseIn ns true n
    let group := fun (es : List Surface.Expr) => (es.mapM go).map (·.any id)
    match t.val with
    | .ident path =>
      -- A projection such as r.f is checked using the receiver's type.
      -- A signature-only proposal cannot consume an unresolved dotted path.
      if !path.rest.isEmpty && (ns.resolve t.span (Elaboration.components path)).toOption.isNone then none
      else some (reserved ns t.val)
    | .lit (.bool _) | .lit .unit | .lit (.bit ..) | .lit (.char ..) | .lit (.str ..) => some false
    | .paren e | .block e => implicitUseIn ns nested n e
    | .app f x => group [f, x]
    | .binop a op b => go ⟨t.span, Elaboration.operatorApp a op b⟩
    | .cons a b => go ⟨t.span, Elaboration.operatorApp a ⟨t.span, "::"⟩ b⟩
    | .lambda ps body => do
      if ps.all fun p => (formalGroup p).isSome then
        implicitUseIn ns (nested || !ps.isEmpty) n body
      else
        -- Only a leading parameter group can be generalized this way.
        -- Leave ordinary pattern proposals and nested scopes unchanged.
        guard (!nested && ps.all (patternProposal n))
        let overloaded ← implicitUseIn ns true n body
        guard (overloaded || ps.any partialFormal)
        -- An ordinary definition with grouped simple domains needs
        -- the full arrow key, including any result projected from them.
        -- The linker infers and publishes it from the original RHS.
        if !overloaded && ps.all (fun p => (Elaboration.simple p).isSome) then
          let grouped := ps.any fun p => ((Elaboration.simple p).bind Prod.snd).any fun ty =>
            (Elaboration.PartialDomain.read ns n ty).any fun u => !TupleShape.clear u.val.result
          if grouped then return false
        return true
    | .letIn b body => do
      let (_, rhs) ← Elaboration.bindingRhs b
      group [rhs, body]
    | .set es => do
      guard (ns.typeAt ["set"] == some Sugar.Sets.head)
      let used ← group es
      return used || hasMetadata setTypeKey ns
    | .tuple es | .list es => group es
    | .ite c a b => group [c, a, b]
    | .comprehension false elem bs pred => do
      let constrained := hasMetadata setTypeKey ns
      guard (nested || constrained)
      -- Reserve a guarded payload image before either case expression
      -- could send a qualified definition to an ordinary scheme guide.
      if nested && constrained && (elem.val matches .cases ..) && (pred.val matches .cases ..) then
        return true
      let gs ← Elaboration.Restriction.PairImage.read ns bs
      let used ← group (gs.filterMap (·.domain?) ++ [pred, elem])
      return used || constrained
    | .quant _ bs body => do
      guard (nested && !bs.isEmpty)
      let args ← bs.mapM (Elaboration.Restriction.read ns)
      guard (args.map (·.2.1.val)).Nodup
      group (args.map (·.2.2) ++ [body])
    | _ => none

/-- A bare quantifier stays with the ordinary binder checker. A nonempty
lambda puts its body in a nested position, including a restricted quantifier. -/
def implicitUse (ns : Namespace) : Nat → Surface.Expr → Option Bool :=
  fun fuel e => implicitUseIn ns false fuel (proposalHead e)

end Silmaril.Logic.Lem.Classes.Adapter
