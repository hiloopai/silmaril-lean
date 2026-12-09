module

/-!
# A syntax-only ECMAScript AST for a Script/Module slice

This is the abstract syntax produced by `Silmaril.Parse.EcmaScript.parser`. It
follows the syntactic grammar of ECMA-262, 17th edition (ECMAScript 2026,
June 2026, <https://262.ecma-international.org/17.0/>), restricted to the slice
documented in `Silmaril.Parse.EcmaScript.Defs`. It is a syntax tree only: there
is no evaluator, no realm, no host or browser semantics.

Design choices:

* Parentheses are not represented. `(a)` and `a` give the same tree; the
  parser uses parenthesization only where the grammar does (for example the
  `??`/`||` mixing rule and the arrow-parameter cover grammar).
* Numeric literals keep their source text (`number "0x1F"`); no conversion to
  IEEE 754 binary64 or BigInt values is performed.
* String literals keep their string value (the SV of ECMA-262 §12.9.4.1), with
  escapes decoded. The slice only accepts literals whose SV is well-formed
  Unicode, so a Lean `String` represents it exactly.
* `new X` and `new X()` both give `new X []`.
* Optional chains follow ESTree's `ChainExpression`: `optionalChain e` marks
  the extent of one `OptionalExpression` (§13.3.9), the extent that a `?.` short-circuits,
  and the `?.` links inside it are `optionalMember`, `optionalIndex` and
  `optionalCall`. Ordinary links inside a chain stay `member`, `index` and
  `call`. So `a?.b.c` is `optionalChain (member (optionalMember a "b") "c")`,
  while `(a?.b).c` is `member (optionalChain (optionalMember a "b")) "c"`.
* Arguments and array elements are `Element`s, which may be spread (`...e`).
* Binary operators are kept apart from the short-circuit operators `&&`, `||`
  and `??`, as in ECMA-262's `LogicalANDExpression`/`CoalesceExpression`.
-/

@[expose] public section

namespace Silmaril.Parse.EcmaScript

/-- The goal symbol: `Script` (ECMA-262 §16.1) or `Module` (§16.2). -/
inductive Goal where
  | script
  | module
  deriving Repr, DecidableEq, Inhabited

/-- Declaration keywords of `VariableStatement` and `LexicalDeclaration`. -/
inductive VarKind where
  | varDecl
  | letDecl
  | constDecl
  deriving Repr, DecidableEq, Inhabited

/-- Prefix operators of `UnaryExpression` (§13.5). -/
inductive UnaryOp where
  | neg | plus | not | bitNot | typeof | void | delete
  deriving Repr, DecidableEq, Inhabited

/-- `++` and `--` (§13.4). -/
inductive UpdateOp where
  | inc | dec
  deriving Repr, DecidableEq, Inhabited

/-- Binary operators from `ExponentiationExpression` to `BitwiseORExpression`
(§13.6–§13.12). -/
inductive BinaryOp where
  | exp | mul | div | mod | add | sub | shl | sar | shr
  | lt | gt | le | ge | instanceof | inOp
  | eq | ne | strictEq | strictNe
  | bitAnd | bitXor | bitOr
  deriving Repr, DecidableEq, Inhabited

/-- Short-circuit operators (§13.13). -/
inductive LogicalOp where
  | and | or | coalesce
  deriving Repr, DecidableEq, Inhabited

/-- `AssignmentOperator`, plus `=` and the logical assignments (§13.15). -/
inductive AssignOp where
  | assign | mul | div | mod | add | sub | shl | sar | shr
  | bitAnd | bitXor | bitOr | exp | and | or | coalesce
  deriving Repr, DecidableEq, Inhabited

/-- A `PropertyName` in an object literal: an `IdentifierName` (reserved words
included), a string literal or a numeric literal (kept as source text). -/
inductive PropertyKey where
  | name (name : String)
  | string (value : String)
  | number (text : String)
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- Expressions (§13). -/
  inductive Expr where
    | thisExpr
    | ident (name : String)
    | null
    | bool (value : Bool)
    | number (text : String)
    | string (value : String)
    | array (elements : List Element)
    | object (properties : List Property)
    | function (f : FunctionDef)
    | arrow (isAsync : Bool) (params : List String) (body : ArrowBody)
    | member (object : Expr) (property : String)
    | index (object : Expr) (property : Expr)
    | call (callee : Expr) (arguments : List Element)
    | new (callee : Expr) (arguments : List Element)
    /-- One `OptionalExpression` (§13.3.9): the extent a `?.` short-circuits. -/
    | optionalChain (expression : Expr)
    /-- `object?.property`, inside an `optionalChain`. -/
    | optionalMember (object : Expr) (property : String)
    /-- `object?.[property]`, inside an `optionalChain`. -/
    | optionalIndex (object : Expr) (property : Expr)
    /-- `callee?.(arguments)`, inside an `optionalChain`. -/
    | optionalCall (callee : Expr) (arguments : List Element)
    /-- `import(specifier)` or `import(specifier, options)` (§13.3.10). -/
    | importCall (specifier : Expr) (options : Option Expr)
    /-- `import.meta` (§13.3.12), `Module` goal only. -/
    | importMeta
    | unary (op : UnaryOp) (argument : Expr)
    | update (op : UpdateOp) (isPrefix : Bool) (argument : Expr)
    | binary (op : BinaryOp) (left right : Expr)
    | logical (op : LogicalOp) (left right : Expr)
    | conditional (test consequent alternate : Expr)
    | assign (op : AssignOp) (target value : Expr)
    | await (argument : Expr)
    /-- The comma operator, left-nested: `a, b, c` is `sequence (sequence a b) c`. -/
    | sequence (left right : Expr)

  /-- An argument (§13.3.8) or array element (§13.2.4): an expression or a
  spread `...e`. -/
  inductive Element where
    | expr (expression : Expr)
    | spread (argument : Expr)

  /-- `PropertyDefinition`: `key: value`, the shorthand `name`, or a spread
  `...e` (§13.2.5). -/
  inductive Property where
    | init (key : PropertyKey) (value : Expr)
    | shorthand (name : String)
    | spread (argument : Expr)

  /-- The body of an arrow function: a concise expression or a block body. -/
  inductive ArrowBody where
    | expr (body : Expr)
    | block (body : List Stmt)

  /-- A function declaration or expression with simple parameters (§15.2, §15.8). -/
  inductive FunctionDef where
    | mk (name : Option String) (isAsync : Bool) (params : List String) (body : List Stmt)

  /-- One `name` or `name = init` of a declaration. -/
  inductive Declarator where
    | mk (name : String) (init : Option Expr)

  /-- Statements and declarations (§14). -/
  inductive Stmt where
    | decl (kind : VarKind) (declarators : List Declarator)
    | function (f : FunctionDef)
    | expr (expression : Expr)
    | block (body : List Stmt)
    | empty
    | ifElse (test : Expr) (consequent : Stmt) (alternate : Option Stmt)
    | whileLoop (test : Expr) (body : Stmt)
    | breakStmt
    | continueStmt
    | returnStmt (argument : Option Expr)
    | throwStmt (argument : Expr)
    | tryStmt (block : List Stmt) (handler : Option Catch) (finalizer : Option (List Stmt))

  /-- A `catch` clause, with an optional simple parameter. -/
  inductive Catch where
    | mk (param : Option String) (body : List Stmt)
end

deriving instance Repr for Expr, Element, Property, ArrowBody, FunctionDef, Declarator, Stmt, Catch
deriving instance BEq for Expr, Element, Property, ArrowBody, FunctionDef, Declarator, Stmt, Catch

/-- `ModuleExportName`: an `IdentifierName` or a string literal (§16.2.2). -/
inductive ModuleExportName where
  | name (name : String)
  | string (value : String)
  deriving Repr, DecidableEq, Inhabited

/-- The name a `ModuleExportName` denotes. -/
def ModuleExportName.value : ModuleExportName → String
  | .name n => n
  | .string s => s

/-- `ImportSpecifier`: `imported as localName`, or `localName` alone. -/
structure ImportSpecifier where
  imported : ModuleExportName
  localName : String
  deriving Repr, BEq

/-- `NameSpaceImport` or `NamedImports`. -/
inductive ImportBindings where
  | namespace (localName : String)
  | named (specifiers : List ImportSpecifier)
  deriving Repr, BEq

/-- `ImportDeclaration` (§16.2.2). `import "m"` has neither a default binding
nor bindings; `import {} from "m"` has `bindings = some (named [])`. -/
structure ImportDecl where
  defaultBinding : Option String
  bindings : Option ImportBindings
  source : String
  deriving Repr, BEq

/-- `ExportSpecifier`: `localName as exported`, or one name for both. -/
structure ExportSpecifier where
  localName : ModuleExportName
  exported : ModuleExportName
  deriving Repr, BEq

/-- `ExportDeclaration` (§16.2.3). -/
inductive ExportDecl where
  /-- `export var …`, `export let …`, `export const …`, `export function …`. -/
  | declaration (declaration : Stmt)
  /-- `export default function …` (the name is optional). -/
  | defaultFunction (f : FunctionDef)
  /-- `export default AssignmentExpression;`. -/
  | defaultExpr (expression : Expr)
  /-- `export { … }` or `export { … } from "m"`. -/
  | named (specifiers : List ExportSpecifier) (source : Option String)
  /-- `export * from "m"` or `export * as name from "m"`. -/
  | star (exported : Option ModuleExportName) (source : String)
  deriving Repr, BEq

/-- `ModuleItem` (§16.2). -/
inductive ModuleItem where
  | importDecl (declaration : ImportDecl)
  | exportDecl (declaration : ExportDecl)
  | stmt (statement : Stmt)
  deriving Repr, BEq

/-- A parsed `Script` or `Module`. -/
inductive Program where
  | script (body : List Stmt)
  | module (body : List ModuleItem)
  deriving Repr, BEq

end Silmaril.Parse.EcmaScript
