module

public import Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Defs
public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Field
public import Silmaril.Logic.Lem.Directives.Inactive.Family.Check
public import Silmaril.Logic.Lem.Classes.Adapter.Private.Thms

/-! # Checking excluded function representations at their original scopes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} {d : Spine t ss} {path : Key} {l : Surface.Span}

/-- Only a local key can use a local pending specification. Retain
declared type parameter names on qualified imports. -/
def promise (a : Inactive.Site d path l) (k : Key) : Option Classes.Adapter.Spec :=
  let x := k.getLast?.getD ""
  if k = a.scope.key x then a.info.spec a.scope x else a.info.specs.lookup k

/-- An unavailable subject has only its plain type in the interface.
Recover any dictionary prefix from the original checked class notes. -/
inductive Subject (a : Inactive.Site d path l) (k : Key) : Classes.Adapter.Spec → Prop where
  | promised {req} : promise a k = some req → Subject a k req
  | overloaded {req} : a.info.original a.scope k = some req → Subject a k req
  | plain {s} : a.info.context.methods.lookup k = none → a.info.context.qualified.lookup k = none →
      profile a.world k = some (.value s) → Subject a k (inferredNames s.arity, ⟨s, []⟩)
  | unavailable {sig q} : a.scope.visible.unavailableAt k = some sig →
      Classes.Adapter.PrivateSpec a.info.context a.scope.visible k sig.scheme q → Subject a k (sig.params, q)

def subject (a : Inactive.Site d path l) (k : Key) : Check {req // Subject a k req} :=
  match off : a.scope.visible.unavailableAt k with
  | some sig =>
    match p : a.info.context.privateSpec a.scope.visible k sig.scheme with
    | none => reject l "missing original scheme for unavailable representation subject"
    | some q => .ok ⟨(sig.params, q), .unavailable off (Classes.Adapter.Context.privateSpec_iff.mp p)⟩
  | none =>
    match sig : promise a k with
    | some req => .ok ⟨req, .promised sig⟩
    | none =>
      match orig : a.info.original a.scope k with
      | some req => .ok ⟨req, .overloaded orig⟩
      | none =>
        match h : profile a.world k with
        | some (.value s) =>
          match m : a.info.context.methods.lookup k, q : a.info.context.qualified.lookup k with
          | none, none => .ok ⟨(inferredNames s.arity, ⟨s, []⟩), .plain m q h⟩
          | _, _ => reject l "missing original overload scheme"
        | _ => reject l "representation needs a preceding non-numeric scheme"

/-- The compiler checks a replacement with the formals alone.
Any class prerequisite of the RHS must resolve at that site. -/
def bare (req : Classes.Adapter.Spec) : Classes.Adapter.Spec := (req.1, ⟨req.2.plain, []⟩)

def publicScheme (a : Inactive.Site d path l) (k : Key) (req : Classes.Adapter.Spec) : Core.Scheme :=
  if (a.scope.visible.unavailableAt k).isSome then req.2.plain else req.2.lower

structure Body (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (kind : Surface.Component) (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) where
  off : (t == dst) = false
  pureLem : quoted rhs = false
  site : Inactive.Site d path l
  key : Key
  template : Linker.TemplateAt dst site.scope (.directive (.termRep dst kind id xs (.replacement rhs)))
    key none xs.length (curry (xs.map variablePattern) rhs)
  req : Classes.Adapter.Spec
  prior : Subject site key req
  finalType : declared d.development key = some (.value (publicScheme site key req))
  clear : TupleShape.clear req.2.plain.body
  arity : xs.length ≤ Directives.arity req.2.plain.body
  fuel : Nat
  body : Candidate site key (bare req) (curry (xs.map variablePattern) rhs) fuel

def check (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (kind : Surface.Component) (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr)
    (fuel := 512) : Check (Body d path l dst kind id xs rhs) := do
  if off : (t == dst) = false ∧ quoted rhs = false then
    let a ← locate d path l fuel
    match eq : kind with
    | .function =>
      let ⟨⟨k, hk⟩⟩ ← (Linker.address a.scope.visible .function id).map ULift.up
      let ⟨⟨req, prior⟩⟩ ← (subject a k).map ULift.up
      let ps := xs.map variablePattern
      if ok : Linker.formalsOK a.scope.visible ps ∧ xs.length ≤ Directives.arity req.2.plain.body ∧
          Linker.locked dst a.scope.visible id k = false then
        if sig : declared d.development k = some (.value (publicScheme a k req)) ∧
            TupleShape.clear req.2.plain.body then
          let ⟨b⟩ ← (candidate a k (bare req) (curry ps rhs) fuel).map ULift.up
          let template := Linker.TemplateAt.replacement (dst := dst) (t := dst) (e := rhs)
            (by cases dst <;> rfl) hk ok.1 ok.2.2
          return ⟨off.1, off.2, a, k, eq.symm ▸ template, req, prior,
            sig.1, sig.2, ok.2.1, fuel, b⟩
        else reject l "excluded representation scheme mismatch or ambiguous tuple grouping"
      else reject l "invalid formals or locked representation subject"
    | _ => reject l "unsupported excluded representation component"
  else reject l "selected or foreign replacement requires its own interpretation"

/-- Keep the entire occurrence, including the component. An unsupported
component with an unquoted RHS must fail the check. -/
structure Input where
  dst : Surface.Target
  kind : Surface.Component
  id : Surface.Path
  xs : List Surface.Name
  rhs : Surface.Expr

def input? : Surface.DeclNode → Option Input
  | .directive (.termRep dst kind id xs (.replacement rhs)) => some ⟨dst, kind, id, xs, rhs⟩
  | _ => none

universe u

def Coverage (targets : List Surface.Target) (W : Input → Type u) : Option Input → Prop
  | none => True
  | some x => targets.contains x.dst ∨ quoted x.rhs ∨ Nonempty (W x)

def assess (targets : List Surface.Target) {W : Input → Type u} (f : ∀ x, Check (W x)) :
    (opt : Option Input) → Check (PLift (Coverage targets W opt))
  | none => .ok ⟨trivial⟩
  | some x =>
    if on : targets.contains x.dst then .ok ⟨.inl on⟩
    else if q : quoted x.rhs then .ok ⟨.inr (.inl q)⟩
    else (f x).map fun b => ⟨.inr (.inr ⟨b⟩)⟩

/-- An ordinary value, a family and a record selector have different
identity and typing evidence. A field cannot justify a function site. -/
inductive Checked (ordinary family selector : Type 1) : Surface.Component → Type 1 where
  | value : ordinary → Checked ordinary family selector .function
  | sized : family → Checked ordinary family selector .function
  | field : selector → Checked ordinary family selector .field

def dispatch {A B C : Type 1} (l : Surface.Span)
    (ordinary : Unit → Check A) (family : Unit → Check B) (selector : Unit → Check C) :
    (kind : Surface.Component) → Check (Checked A B C kind)
  | .function => match ordinary () with
    | .ok a => .ok (.value a)
    | .error err => match family () with
      | .ok b => .ok (.sized b)
      | .error other => reject l (err.message ++ ", family: " ++ other.message)
  | .field => (selector ()).map Checked.field
  | _ => reject l "expected a function or field representation"

abbrev Witness (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (kind : Surface.Component) (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :=
  Checked (Body d path l dst .function id xs rhs) (Family.Body d path l (.rep dst id xs rhs))
    (Field.Body d path l dst id xs rhs) kind

def checkWitness (d : Spine t ss) (k : Key) (l : Surface.Span) (dst : Surface.Target)
    (kind : Surface.Component) (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :
    Check (Witness d k l dst kind id xs rhs) :=
  dispatch l (fun _ => check d k l dst .function id xs rhs)
    (fun _ => Family.check d k l (.rep dst id xs rhs)) (fun _ => Field.check d k l dst id xs rhs) kind

def Covered (d : Spine t ss) (p : Key × Surface.Decl) : Prop :=
  Coverage [t] (fun x => Witness d p.1 p.2.span x.dst x.kind x.id x.xs x.rhs) (input? p.2.val)

def checkOne (d : Spine t ss) (p : Key × Surface.Decl) : Check (PLift (Covered d p)) :=
  assess [t] (fun x => checkWitness d p.1 p.2.span x.dst x.kind x.id x.xs x.rhs) (input? p.2.val)

/-- The coverage statement keeps the foreign case distinct from
evidence of a typed Lem replacement. -/
def checkReplacements (d : Spine t ss) : Check (PLift (∀ p ∈ declarations d.source.inputs, Covered d p)) :=
  checkAll (checkOne d) (declarations d.source.inputs)

variable (h : Spine .hol ss) (i : Spine .isabelle ss)

abbrev Pair (k : Key) (l : Surface.Span) (dst : Surface.Target) (kind : Surface.Component)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :=
  {p : Body h k l dst kind id xs rhs × Body i k l dst kind id xs rhs //
    p.1.key = p.2.key ∧ p.1.req.2 = p.2.req.2 ∧ sameScope p.1.site.scope.visible p.2.site.scope.visible ∧
      p.1.site.info.context.factories = p.2.site.info.context.factories}

attribute [local instance] Private.profileEq

def checkPair (k : Key) (l : Surface.Span) (dst : Surface.Target) (kind : Surface.Component)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) : Check (Pair h i k l dst kind id xs rhs) := do
  let a ← check h k l dst kind id xs rhs
  let c ← check i k l dst kind id xs rhs
  if ok : a.key = c.key ∧ a.req.2 = c.req.2 ∧ sameScope a.site.scope.visible c.site.scope.visible ∧
      a.site.info.context.factories = c.site.info.context.factories then
    return ⟨(a, c), ok⟩
  else reject l "different excluded representation subjects, schemes, scopes or instances"

abbrev Paired (k : Key) (l : Surface.Span) (dst : Surface.Target) (kind : Surface.Component)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :=
  Checked (Pair h i k l dst .function id xs rhs) (Family.Pair h i k l (.rep dst id xs rhs))
    (Field.Pair h i k l dst id xs rhs) kind

def checkPaired (k : Key) (l : Surface.Span) (dst : Surface.Target) (kind : Surface.Component)
    (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.Expr) :
    Check (Paired h i k l dst kind id xs rhs) :=
  dispatch l (fun _ => checkPair h i k l dst .function id xs rhs)
    (fun _ => Family.checkPair h i k l (.rep dst id xs rhs)) (fun _ => Field.checkPair h i k l dst id xs rhs) kind

def Joint (path : Key) (l : Surface.Span) : Surface.Directive → Prop
  | .typeRep dst p xs rhs => TypeRep.Covered [.hol, .isabelle] dst rhs (TypeRep.Pair h i path l dst p xs rhs)
  | j => Coverage [.hol, .isabelle] (fun x => Paired h i path l x.dst x.kind x.id x.xs x.rhs) (input? (.directive j))

def checkJoint (path : Key) (l : Surface.Span) : (j : Surface.Directive) → Check (PLift (Joint h i path l j))
  | .typeRep dst p xs rhs => TypeRep.assess [.hol, .isabelle] dst rhs fun _ => TypeRep.checkPair h i path l dst p xs rhs
  | .termRep dst kind id xs rep =>
    assess [.hol, .isabelle] (fun x => checkPaired h i path l x.dst x.kind x.id x.xs x.rhs)
      (input? (.directive (.termRep dst kind id xs rep)))
  | .compileMessage .. | .renameModule .. | .rename .. | .asciiRep .. | .sorts .. | .flag ..
  | .termination .. | .patternMatch .. => .ok ⟨trivial⟩

end Silmaril.Logic.Lem.Directives.Inactive.Replacement

namespace Silmaril.Logic.Lem.Directives.Inactive
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Spine t ss)

/-- Single-selection counterpart of the directive checks in the strict
pair. Selected declarations and native syntax keep separate obligations. -/
def checkTemplates : Check (PLift (∀ p ∈ declarations d.source.inputs,
    InlineChecked d p ∧ Replacement.Covered d p ∧ TypeRep.One d p)) :=
  checkAll (fun p => do
    let a ← checkInlineAt d p
    let b ← Replacement.checkOne d p
    let c ← TypeRep.checkOne d p
    return ⟨a.down, b.down, c.down⟩) (declarations d.source.inputs)

end Silmaril.Logic.Lem.Directives.Inactive
