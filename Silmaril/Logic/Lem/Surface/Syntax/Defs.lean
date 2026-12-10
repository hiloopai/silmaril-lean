module

/-!
# Lem source language

Untyped input to resolution and elaboration. Locations describe half-open physical byte
ranges into `File.source`. Line numbers and file names follow preprocessor directives.
See `docs/projects/logic/lem-surface.md` for the reference revision and grammar.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface

structure Position where
  file : String
  offset : Nat := 0
  line : Nat := 1
  column : Nat := 1
  deriving Repr, BEq, Inhabited

structure Span where
  start : Position
  stop : Position
  deriving Repr, BEq, Inhabited

structure Located (α : Type) where
  span : Span
  val : α
  deriving Repr, BEq

structure Diagnostic where
  span : Span
  message : String
  deriving Repr, BEq

instance : ToString Diagnostic where
  toString d :=
    let p := d.span.start
    s!"{p.file}:{p.line}:{p.column}: {d.message}"

abbrev Name := Located String

/-- Dots in an identifier may denote module qualification or field selection. -/
structure Path where
  root : Name
  rest : List Name
  deriving Repr, BEq

inductive Param where
  | ty (name : Name)
  | length (name : Name)
  deriving Repr

inductive LengthNode where
  | var (name : String)
  | const (n : Nat)
  | paren (arg : Located LengthNode)
  | times (left right : Located LengthNode)
  | plus (left right : Located LengthNode)
  deriving Repr

abbrev Length := Located LengthNode

inductive TypeNode where
  | wild
  | var (name : String)
  | app (ctor : Path) (args : List (Located TypeNode))
  | backend (ctor : String) (args : List (Located TypeNode))
  | length (n : Length)
  | paren (ty : Located TypeNode)
  | tuple (items : List (Located TypeNode))
  | arrow (domain codomain : Located TypeNode)
  deriving Repr

abbrev Ty := Located TypeNode

inductive RangeConstraint where
  | fixed (left right : Length)
  | bounded (left right : Length)
  deriving Repr

structure Quantification where
  params : List Param
  classes : List (Path × Param) := []
  ranges : List RangeConstraint := []
  deriving Repr

structure Scheme where
  quant : Option Quantification
  body : Ty
  deriving Repr

inductive Literal where
  | bool (b : Bool)
  | num (spelling : String) (value : Nat)
  | str (spelling decoded : String)
  | char (spelling : String) (code : Nat)
  | unit
  | bit (b : Bool)
  deriving Repr, BEq

/-- Payload of a validated string literal. The spelling in `Literal.str`
is for printing and directives. The second field preserves the decoded bytes. -/
def Literal.stringBytes (decoded : String) : List UInt8 := decoded.toUTF8.data.toList

inductive PatternNode where
  | wild
  | app (head : Path) (args : List (Located PatternNode))
  | typed (pat : Located PatternNode) (ty : Ty)
  | alias (pat : Located PatternNode) (name : Name)
  | add (name : Name) (n : Nat)
  | record (fields : List (Path × Located PatternNode))
  | vector (items : List (Located PatternNode))
  | vectorConcat (items : List (Located PatternNode))
  | tuple (items : List (Located PatternNode))
  | list (items : List (Located PatternNode))
  | paren (pat : Located PatternNode)
  | cons (head tail : Located PatternNode)
  | lit (value : Literal)
  deriving Repr

abbrev Pattern := Located PatternNode

inductive BindingHead where
  | value (pat : Pattern)
  | function (name : Name) (params : List Pattern)
  deriving Repr

structure Binding (α : Type) where
  head : BindingHead
  annotation : Option Ty
  body : α
  deriving Repr

inductive Binder (α : Type) where
  | name (x : Name)
  | set (pat : Pattern) (domain : α)
  | list (pat : Pattern) (domain : α)
  deriving Repr

inductive ExprNode where
  | ident (id : Path)
  | backend (text : String)
  | lengthVar (name : String)
  | lit (value : Literal)
  | app (fn arg : Located ExprNode)
  | binop (left : Located ExprNode) (op : Name) (right : Located ExprNode)
  | cons (head tail : Located ExprNode)
  | typed (expr : Located ExprNode) (ty : Ty)
  | paren (expr : Located ExprNode)
  | block (expr : Located ExprNode)
  | tuple (items : List (Located ExprNode))
  | list (items : List (Located ExprNode))
  | set (items : List (Located ExprNode))
  | vector (items : List (Located ExprNode))
  | access (vector : Located ExprNode) (first : Length) (last : Option Length)
  | record (base : Option (Located ExprNode)) (fields : List (Path × Located ExprNode))
  | field (expr : Located ExprNode) (field : Path)
  | ite (cond yes no : Located ExprNode)
  | lambda (params : List Pattern) (body : Located ExprNode)
  /-- An absent scrutinee denotes `function … end`. -/
  | cases (scrutinee : Option (Located ExprNode)) (arms : List (Pattern × Located ExprNode))
  | letIn (binding : Binding (Located ExprNode)) (body : Located ExprNode)
  | quant (universal : Bool) (binders : List (Binder (Located ExprNode))) (body : Located ExprNode)
  /-- Empty binders denote the implicit set comprehension. -/
  | comprehension (isList : Bool) (elem : Located ExprNode)
      (binders : List (Binder (Located ExprNode))) (pred : Located ExprNode)
  | doBlock (monad : Path) (binds : List (Pattern × Located ExprNode)) (result : Located ExprNode)
  deriving Repr

abbrev Expr := Located ExprNode

inductive Target where
  | hol | ocaml | coq | isabelle | tex | html | lem
  deriving Repr, BEq

inductive Targets where
  | all | only (ts : List Target) | except (ts : List Target) | nonExec
  deriving Repr, BEq

inductive ModuleAction where
  | openOnly | includeOnly | importOnly | openImport | includeImport
  deriving Repr, BEq

inductive TypeBody where
  | opaque
  | abbrev (ty : Ty)
  | record (fields : List (Name × Ty))
  | variant (ctors : List (Name × List Ty))
  deriving Repr

structure TypeDef where
  name : Name
  params : List Param
  nameSection : Option (Name × String)
  body : TypeBody
  deriving Repr

inductive ValueDef where
  | plain (targets : Targets) (binding : Binding Expr)
  | inline (targets : Targets) (binding : Binding Expr)
  | transform (targets : Targets) (binding : Binding Expr)
  | recursive (targets : Targets) (clauses : List (Binding Expr))
  deriving Repr

structure Method where
  targets : Targets
  name : Name
  ascii : Option String
  ty : Ty
  deriving Repr

structure Relation where
  name : Name
  scheme : Scheme
  witness : Option Name
  check : Option Name
  functions : List (Name × Ty)
  deriving Repr

structure Rule where
  name : Name
  binders : List (Name × Option Ty)
  premise : Expr
  relation : Name
  args : List Expr
  deriving Repr

inductive Component where
  | function | field | ty | mod
  deriving Repr, BEq

inductive Fixity where
  | default | right (prec : Nat) | left (prec : Nat) | nonAssoc (prec : Nat)
  deriving Repr

inductive TermRep where
  | undefined
  | operator (fixity : Fixity) (text : String)
  | replacement (expr : Expr)
  | special (format : String) (args : List Expr)
  deriving Repr

inductive Directive where
  | compileMessage (targets : Targets) (id : Path) (message : String)
  | renameModule (targets : Targets) (name : Name)
  | rename (targets : Targets) (kind : Component) (id : Path) (name : Name)
  | asciiRep (targets : Targets) (kind : Component) (id : Path) (text : String)
  | termRep (target : Target) (kind : Component) (id : Path) (params : List Name) (rhs : TermRep)
  | typeRep (target : Target) (id : Path) (params : List Param) (rhs : Ty)
  | sorts (target : Target) (id : Path) (sorts : List (Option String))
  | flag (flag value : Name)
  | termination (targets : Targets) (id : Path) (automatic : Bool)
  | patternMatch (targets : Targets) (exhaustive : Bool) (id : Path)
      (params : List Param) (ctors : List Path) (eliminator : Option Path)
  deriving Repr

inductive ClaimKind where
  | lemma | theorem | assertion
  deriving Repr

inductive DeclNode where
  | types (defs : List TypeDef)
  | value (defn : ValueDef)
  | spec (name : Name) (ascii : Option String) (scheme : Scheme)
  | moduleDef (name : Name) (defs : List (Located DeclNode))
  | moduleAlias (name : Name) (path : Path)
  | modules (action : ModuleAction) (paths : List Path)
  | backendModules (action : ModuleAction) (targets : Targets) (names : List String)
  | relations (targets : Targets) (names : List Relation) (rules : List Rule)
  | classDef (isInline : Bool) (name : Name) (param : Param) (methods : List Method)
  | instanceDef (isDefault : Bool) (quant : Option Quantification) (cls : Path)
      (arg : Ty) (defs : List ValueDef)
  | claim (kind : ClaimKind) (targets : Targets) (name : Name) (body : Expr)
  | directive (decl : Directive)
  deriving Repr

abbrev Decl := Located DeclNode

structure File where
  filename : String
  source : String
  decls : List Decl
  deriving Repr

/-- Direct source imports in order, including duplicates. Nested scopes, backend imports
and open/include without import do not request a file (upstream `Ast_util`). -/
def File.imports (file : File) : List Path :=
  file.decls.flatMap fun decl =>
    match decl.val with
    | .modules .importOnly ps | .modules .openImport ps | .modules .includeImport ps => ps
    | _ => []

end Silmaril.Logic.Lem.Surface
