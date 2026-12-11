module

public import Silmaril.Logic.Lem.Directives.Linker.Expression
public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Quotation
public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! # Source rules for metadata and term templates at a linker scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Elaboration

/-- A directive's prefix must name a module even if a value has that name. -/
inductive Address (ns : Namespace) : Surface.Component → Surface.Path → Key → Prop where
  | value {p m x k} : ns.ContainsModule (components p).dropLast m →
      (components p).getLast? = some x → m.values.lookup x = some k → Address ns .function p k
  | mod {p m} : ns.ContainsModule (components p) m → Address ns .mod p m.identity
  | builtin {p} : components p ∈ [["bool"], ["nat"], ["list"]] → Address ns .ty p (components p)
  | ty {p c} : ns.typeAt (components p) = some c → Address ns .ty p (c.modulePath ++ [c.name])

/-- These operations have no authority to change the symbol table or model.
The extra ASCII spelling is a lexical alias for the same identity. -/
inductive Metadata (s : Scope) : Surface.Directive → Subject → Admin → Prop where
  | message {ts p k text} : Address s.visible .function p k →
      Metadata s (.compileMessage ts p text) ⟨.function, k⟩ (.message text)
  | termination {ts p k auto} : Address s.visible .function p k →
      Metadata s (.termination ts p auto) ⟨.function, k⟩ (.termination auto)
  | current {ts x} : Metadata s (.renameModule ts x) ⟨.mod, s.path⟩ (.rename x.val)
  | rename {ts kind p k x} : Address s.visible kind p k →
      Metadata s (.rename ts kind p x) ⟨kind, k⟩ (.rename x.val)
  | ascii {ts p k name} : Address s.visible .function p k → simpleAscii name →
      Metadata s (.asciiRep ts .function p name) ⟨.function, k⟩ (.ascii name (ts == .all))
  | fieldAscii {ts p k name} : s.visible.fieldAt (components p) = some k → simpleAscii name →
      Metadata s (.asciiRep ts .field p name) ⟨.field, k⟩ (.ascii name (ts == .all))

def paramsOf (b : Surface.Binding Surface.Expr) : List Surface.Pattern :=
  match b.head with
  | .function _ ps => ps
  | .value _ => []

/-- An ordinary parameter pattern must bind a distinct variable. A
representation declares names directly, so only distinctness applies there. -/
def formalsOK (ns : Namespace) (ps : List Surface.Pattern) : Bool :=
  decide (distinct ps) && ps.all fun p =>
    (simple p).any fun (n, _) => (ns.constructorAt [n.val]).isNone

/-- Specific representations lock their slot. An unrestricted inline is a
fallback and can be overridden. Only visible metadata for this key counts. -/
def locked (target : Surface.Target) (ns : Namespace) (p : Surface.Path) (k : Key) : Bool :=
  (sources ns p k).any fun d => match d with
    | .directive (.termRep dst .function ..) => target == dst
    | .value (.inline .all _) | .value (.transform .all _) => false
    | _ => isTemplate target d

/-- Unqualified inline bindings normally introduce a local key. A local
ASCII alias instead denotes the key of its specification or declaration. -/
inductive Destination (s : Scope) (x : Surface.Name) : Key → Option String → Prop where
  | local : x.val ∉ s.aliases → Destination s x (s.key x.val)
      (if s.defined.contains x.val then none else some x.val)
  | alias {k} : x.val ∈ s.aliases → s.visible.values.lookup x.val = some k → Destination s x k none
  | pending {y} : x.val ∈ s.aliases → s.visible.values.lookup x.val = some (s.key y) →
      (s.pending.lookup y).isSome → Destination s x (s.key y) (some y)

inductive BindingAt (t : Surface.Target) :
    Surface.DeclNode → Surface.Binding Surface.Expr → Prop where
  | inline {ts b} : selected t ts → BindingAt t (.value (.inline ts b)) b
  | transform {b} : BindingAt t (.value (.transform .all b)) b

/-- A local val in the preceding part of this block. Use the signature
frozen there. A dictionary or length parameter needs its own adapter. -/
structure PlainPromise (s : Scope) (x : String) (sig : Signature) : Prop where
  pending : s.pending.lookup x = some sig
  origin : ∃ l n ascii ty, ⟨l, .spec n ascii ty⟩ ∈ s.block.take (s.block.length - s.remaining.length) ∧
    n.val = x ∧ parameters ty.quant = some sig.params

/-- The RHS is the original, annotated and curried expression. A replacement
uses exactly the term representation's formals, in surface order. -/
inductive TemplateAt (t : Surface.Target) (s : Scope) :
    Surface.DeclNode → Key → Option String → Nat → Surface.Expr → Prop where
  | binding {d b x rhs k fresh} : BindingAt t d b → bindingRhs b = some (x, rhs) →
      Destination s x k fresh → formalsOK s.visible (paramsOf b) →
      locked t s.visible ⟨x, []⟩ k = false → TemplateAt t s d k fresh (paramsOf b).length rhs
  | aliasDefinition {ts b x rhs y} : selected t ts → bindingRhs b = some (x, rhs) →
      x.val ∈ s.aliases → s.visible.values.lookup x.val = some (s.key y) →
      (s.pending.lookup y).isSome → formalsOK s.visible (paramsOf b) →
      TemplateAt t s (.value (.plain ts b)) (s.key y) (some y) (paramsOf b).length rhs
  | infixName {dst p k fx text} : (t == dst) → Address s.visible .function p k →
      locked t s.visible p k = false →
      TemplateAt t s (.directive (.termRep dst .function p [] (.operator fx text)))
        k none 0 ⟨p.root.span, .backend text⟩
  | replacement {dst p k xs e} : (t == dst) → Address s.visible .function p k →
      distinct (xs.map variablePattern) → locked t s.visible p k = false →
      TemplateAt t s (.directive (.termRep dst .function p xs (.replacement e))) k none
        xs.length (curry (xs.map variablePattern) e)
  | fromSpec {dst p x xs e sig} : (t == dst) → Address s.visible .function p (s.key x) →
      distinct (xs.map variablePattern) → locked t s.visible p (s.key x) = false →
      PlainPromise s x sig → Inactive.Replacement.quoted e = false →
      TemplateAt t s (.directive (.termRep dst .function p xs (.replacement e))) (s.key x) (some x)
        xs.length (curry (xs.map variablePattern) e)

def typeFormals (xs : List Surface.Param) : Option (List String) :=
  xs.mapM fun x => match x with
    | .ty name => some name.val
    | .length _ => none

def appliedSource (p : Surface.Path) (ps : List String) : Surface.TypeNode :=
  .app p (ps.map fun x => ⟨p.root.span, .var x⟩)

/-- The saturated subject and the replacement must both form the same
Core type under distinct rigid parameters. Consequently they have identical
carriers for all type models, even for parameterized nominal constructors. -/
inductive SameType (t : Surface.Target) (s : Scope) : Surface.DeclNode → Key → Prop where
  | mk {dst p xs rhs k ps a} : (t == dst) → Address s.visible .ty p k →
      typeFormals xs = some ps → ps.Nodup → TypeIn s.visible ps (appliedSource p ps) a →
      TypeIn s.visible ps rhs.val a → SameType t s (.directive (.typeRep dst p xs rhs)) k

/-- Requested lexical publication. No semantic symbol is allocated for a
replacement of a value that already exists. -/
def annotateKey (k : Key) : Publication := {subjects := [k]}

/-- Recover a primary only in the current block. In particular, the last
component of an imported key may coincide with a local pending name. -/
def localPromise (s : Scope) (k : Key) : Bool :=
  let x := k.getLast?.getD ""
  decide (k = s.key x) && s.promised x

def adminPub (s : Scope) (sym : Subject) : Admin → Publication
  | .ascii name true =>
    if localPromise s sym.key then
      {subjects := [sym.key], pendingAliases := [(name, sym.key.getLast?.getD "")]}
    else {subjects := [sym.key], aliases := [(name, sym.key)]}
  | _ => annotateKey sym.key

def templatePub (k : Key) : Option String → Publication
  | some x => {values := [x]}
  | none => annotateKey k

/-- Keep a specification's ASCII spelling in the annotation history as
well as discharging its signature by the common pending-binding rules. -/
def specPub (x spelling : String) (sig : Signature)
    (shape : Option (Shape.Scheme sig.scheme) := none) : Publication :=
  {metadata := [x], pending := some (x, some spelling, sig)
   schemeKeys := shape.toList.map fun k => (x, ⟨sig.scheme, k⟩)}

inductive Command where
  | spec (x spelling : String) (sig : Signature) (shape : Option (Shape.Scheme sig.scheme))
  | ignore
  | admin (sym : Subject) (effect : Admin)
  | typeRep (k : Key)
  | template (key : Key) (fresh : Option String) (count : Nat) (rhs : Surface.Expr)

def Command.publication (s : Scope) : Command → Publication
  | .spec x y sig shape => specPub x y sig shape
  | .ignore => {}
  | .typeRep k => annotateKey k
  | .admin sym op => adminPub s sym op
  | .template k x .. => templatePub k x

inductive Plans (t : Surface.Target) (s : Scope) : Surface.DeclNode → Command → Prop where
  | typeRep {d k} : SameType t s d k → Plans t s d (.typeRep k)
  | spec {x y ty sig} : simpleAscii y → SpecifiesIn s.visible ty sig →
      (shape : Option {k : Shape.Scheme sig.scheme // Shape.TypeOf s.visible sig.params ty.body.val k.val}) →
      Plans t s (.spec x (some y) ty) (.spec x.val y sig (shape.map Subtype.val))
  | flag {n v} : Plans t s (.directive (.flag n v)) .ignore
  | admin {d sym op} : active t (.directive d) → Metadata s d sym op → Plans t s (.directive d) (.admin sym op)
  | template {d k x n e} : TemplateAt t s d k x n e → Plans t s d (.template k x n e)

end Silmaril.Logic.Lem.Directives.Linker
