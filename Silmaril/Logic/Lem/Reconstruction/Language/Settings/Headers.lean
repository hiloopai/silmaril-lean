module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.AsciiNames
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Families
public import Silmaril.Logic.Lem.Directives.Linker.External.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Field.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Forward.Defs

/-! # Typing directive headers in their declaring namespace -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration Directives.Linker

/-- The subject's public scheme excludes hidden dictionary arguments. -/
inductive Live (g : Store) (k : Key) : Scheme → Type where
  | plain {sig} : g.known k sig → Live g k sig
  | qualified {q} : (Qualified.inventory g).context.qualified.lookup k = some q → Live g k q.plain

def Present (g : Store) (s : Scope) (sym : Directives.Subject) : Prop :=
  match sym.kind with
  | .ty | .mod => True
  | .field => False
  | .function => ¬g.Vacant sym.key ∨ localPromise s sym.key ∨ (s.visible.unavailableAt sym.key).isSome

inductive TypeRhs (ns : Namespace) (ps : Numeric.Source.Params) : Surface.TypeNode → Type where
  | source {rhs} (a : ps.Ty) : Numeric.Source.TypeIn ns ps rhs a → TypeRhs ns ps rhs
  | token {text args} (ys : List (Datatype.Source.Arg ps.profile)) :
      text ≠ "" → Numeric.Source.TypeArgs ns ps args ys → TypeRhs ns ps (.backend text args)

/-- Bare native type constructors may forward implicit arguments. The
ordinary saturated formation check still determines their kinds and arity. -/
inductive Saturates : List Surface.Param → Surface.TypeNode → List Surface.Param → Surface.TypeNode → Prop where
  | explicit {xs rhs} : Saturates xs rhs xs rhs
  | implicit {text xs} : Saturates [] (.backend text []) xs (.backend text (typeArgs xs))

/-- A field subject is read from the selector table, independently
of a same-named function. Constructor laws enter only at realization. -/
structure Selector (t : Surface.Target) (s : Scope) (id : Surface.Path)
    (xs : List Surface.Name) (rep : Surface.TermRep) where
  key : Key
  found : s.visible.fieldAt (components id) = some key
  shape : Shape.Binding
  source : s.visible.HasSelector id shape
  sig : Signature
  same : shape.scheme = sig.scheme
  operands : Directives.operandsOK .field (Directives.arity sig.result) xs rep
  free : Field.locked t s.visible id key = false

/-- External sites can carry a separate printer slot instead of marking
the source subject for expansion. -/
inductive Recorded (s : Scope) (slot : Key) : Publication → Prop where
  | note : Recorded s slot (annotateKey slot)
  | localName {name} : s.key name = slot → Recorded s slot {metadata := [name]}

/-- Rules with no expression operands. Every publication is fixed by
its own subject. No backend string introduces a source module. -/
inductive Header (t : Surface.Target) (g : Store) (s : Scope) : Surface.DeclNode → Publication → Type where
  | spelling {d x y sig shape} : Plans t s d (.spec x y sig shape) →
      Header t g s d (specPub x y sig shape)
  | flag {n v} : Header t g s (.directive (.flag n v)) {}
  | admin {d sym op} : Plans t s d (.admin sym op) → Present g s sym →
      renameFree t s d sym → Header t g s d (adminPub s sym op)
  | fieldAlias {ts id name k} : s.visible.fieldAt (components id) = some k →
      Directives.simpleAscii name → Header t g s (.directive (.asciiRep ts .field id name)) (annotateKey k)
  | asciiLabel {ts kind id name} : Ascii.Label t s ts kind id name →
      Header t g s (.directive (.asciiRep ts kind id name)) (Ascii.publication name)
  | fieldRename {ts id name k} : s.visible.fieldAt (components id) = some k →
      Header t g s (.directive (.rename ts .field id name)) (annotateKey k)
  | unavailable {d pub} : Unavailable.Effect t s d pub → pub.qualifiedUnavailable = none →
      (∀ x ascii sig, pub.unavailable = some (x, ascii, sig) → g.Vacant (s.key x)) →
      Header t g s d pub
  | qualifiedUnavailable {x ty}
      (sig : Classes.Source.SignatureIn s.visible ((Qualified.inventory g).constraints s.visible) ty) :
      Classes.Source.predicates ty ≠ [] → g.Vacant (s.key x.val) →
      Header t g s (.spec x none ty) (Unavailable.qualifiedPub x.val sig.sig)
  | backend {action ts names pub} : selected t ts → names ≠ [] → "" ∉ names →
      (pub = {} ∨ pub = {metadata := ["backend imports"]} ∨
        pub = {metadata := ["backend imports " ++ String.intercalate " " names]}) →
      Header t g s (.backendModules action ts names) pub
  | carrier {id xs rhs params actual k pub} : Address s.visible .ty id k →
      Saturates xs rhs.val params actual → (params.map Directives.paramKey).Nodup →
      (a : (Numeric.Source.partition params).Ty) →
      Numeric.Source.TypeIn s.visible (Numeric.Source.partition params) (.app id (typeArgs params)) a →
      TypeRhs s.visible (Numeric.Source.partition params) actual →
      (pub = annotateKey k ∨ Recorded s (k.dropLast ++ ["target_rep type " ++ k.getLastD ""]) pub) →
      Header t g s (.directive (.typeRep t id xs rhs)) pub
  | sorts {d pub} (u : External.Sorts t s d) : Recorded s (External.slot true u.key) pub →
      Header t g s d pub
  | family {d} (q : Directives.Family.Checked t g.lookup s.visible d) : Header t g s d {}
  | familyAt {ts ex id xs paths elim} : selected t ts → Families.Registration g s.visible ex id xs paths elim →
      Header t g s (.directive (.patternMatch ts ex id xs paths elim)) {}
  | operator {id k fx text sig pub} :
      TemplateAt t s (.directive (.termRep t .function id [] (.operator fx text))) k none 0
        ⟨id.root.span, .backend text⟩ →
      Live g k sig → (text, sig) ∈ g.tokens →
      (pub = annotateKey k ∨ Recorded s (External.slot false k) pub) →
      Header t g s (.directive (.termRep t .function id [] (.operator fx text))) pub
  | fieldOperator {id fx text} (q : Selector t s id [] (.operator fx text)) :
      (text, q.sig.scheme) ∈ g.tokens →
      Header t g s (.directive (.termRep t .field id [] (.operator fx text))) (annotateKey q.key)
  | fieldUndefined {id xs} (q : Selector t s id xs .undefined) :
      Header t g s (.directive (.termRep t .field id xs .undefined)) (annotateKey q.key)

end Silmaril.Logic.Lem.Reconstruction.Language.Settings
