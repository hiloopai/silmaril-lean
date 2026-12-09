module

public import Silmaril.Parse.EcmaScript.Syntax.Defs

/-!
# A canonical S-expression of an ECMAScript syntax tree

`Sexp.program` prints a `Program` as one line in a fixed S-expression format.
The format follows ESTree's node shapes, so a separate normalizer can print the
ESTree output of another parser in the same format (see
`tests/parse/ecmascript-differential`). Two trees are compared by comparing
their strings.

The format is injective by construction: names are ASCII identifiers (the
lexer accepts no other) and appear in double quotes; string values are printed
as parenthesized lists of decimal code points; numeric literals keep their
source text, which contains no space or parenthesis; every node starts with a
distinct head symbol; and absent optional parts print as `_`.

| Tree | S-expression |
|---|---|
| `ident n`, `string s`, `number t` | `(id "n")`, `(str (c₁ c₂ …))`, `(num t)` |
| `member o p`, `index o p` | `(member o "p")`, `(index o p)` |
| `call f as`, `new f as` | `(call f a₁ …)`, `(new f a₁ …)`; a spread element is `(spread e)` |
| `optionalChain e` | `(chain e)` |
| `optionalMember o p`, `optionalIndex o p`, `optionalCall f as` | `(member? o "p")`, `(index? o p)`, `(call? f a₁ …)` |
| `Property.spread e` | `(spread e)` |
| `importCall s o` | `(import s o)` (`o` is `_` when absent) |
| `sequence l r` | `(seq l r)` (left-nested, as ESTree's flat list folds) |
| function | `(fn name async (params…) stmt…)` |
| arrow | `(arrow async (params…) (expr e))` or `(arrow async (params…) (block stmt…))` |
| `tryStmt` | `(try (block …) (catch param (block …)) (block …))` with `_` for absent parts |

Operators print as their ECMAScript spelling, so `binary .add` is `(binary + …)`.
-/

@[expose] public section

namespace Silmaril.Parse.EcmaScript.Sexp

/-- A string value as decimal code points. -/
def codePoints (s : String) : String :=
  "(" ++ " ".intercalate (s.toList.map fun c => toString c.toNat) ++ ")"

def name (n : String) : String := "\"" ++ n ++ "\""

def names (ns : List String) : String := "(" ++ " ".intercalate (ns.map name) ++ ")"

def unaryOp : UnaryOp → String
  | .neg => "-" | .plus => "+" | .not => "!" | .bitNot => "~"
  | .typeof => "typeof" | .void => "void" | .delete => "delete"

def binaryOp : BinaryOp → String
  | .exp => "**" | .mul => "*" | .div => "/" | .mod => "%" | .add => "+" | .sub => "-"
  | .shl => "<<" | .sar => ">>" | .shr => ">>>"
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .instanceof => "instanceof"
  | .inOp => "in" | .eq => "==" | .ne => "!=" | .strictEq => "===" | .strictNe => "!=="
  | .bitAnd => "&" | .bitXor => "^" | .bitOr => "|"

def logicalOp : LogicalOp → String
  | .and => "&&" | .or => "||" | .coalesce => "??"

def assignOp : AssignOp → String
  | .assign => "=" | .mul => "*=" | .div => "/=" | .mod => "%=" | .add => "+=" | .sub => "-="
  | .shl => "<<=" | .sar => ">>=" | .shr => ">>>=" | .bitAnd => "&=" | .bitXor => "^="
  | .bitOr => "|=" | .exp => "**=" | .and => "&&=" | .or => "||=" | .coalesce => "??="

def updateOp : UpdateOp → String
  | .inc => "++" | .dec => "--"

def varKind : VarKind → String
  | .varDecl => "var" | .letDecl => "let" | .constDecl => "const"

def propertyKey : PropertyKey → String
  | .name n => s!"(k {name n})"
  | .string s => s!"(ks {codePoints s})"
  | .number t => s!"(kn {t})"

def optName : Option String → String
  | none => "_"
  | some n => name n

mutual
  def expr : Expr → String
    | .thisExpr => "(this)"
    | .ident n => s!"(id {name n})"
    | .null => "(null)"
    | .bool b => s!"(bool {b})"
    | .number t => s!"(num {t})"
    | .string s => s!"(str {codePoints s})"
    | .array es => "(array" ++ elements es ++ ")"
    | .object ps => "(object" ++ properties ps ++ ")"
    | .function f => function f
    | .arrow a ps b => s!"(arrow {a} {names ps} " ++ arrowBody b ++ ")"
    | .member o p => s!"(member {expr o} {name p})"
    | .index o p => s!"(index {expr o} {expr p})"
    | .call c as => s!"(call {expr c}" ++ elements as ++ ")"
    | .new c as => s!"(new {expr c}" ++ elements as ++ ")"
    | .optionalChain e => s!"(chain {expr e})"
    | .optionalMember o p => s!"(member? {expr o} {name p})"
    | .optionalIndex o p => s!"(index? {expr o} {expr p})"
    | .optionalCall c as => s!"(call? {expr c}" ++ elements as ++ ")"
    | .importCall s o => s!"(import {expr s} {optExpr o})"
    | .importMeta => "(importmeta)"
    | .unary o a => s!"(unary {unaryOp o} {expr a})"
    | .update o p a => s!"(update {updateOp o} {p} {expr a})"
    | .binary o l r => s!"(binary {binaryOp o} {expr l} {expr r})"
    | .logical o l r => s!"(logical {logicalOp o} {expr l} {expr r})"
    | .conditional t c a => s!"(cond {expr t} {expr c} {expr a})"
    | .assign o t v => s!"(assign {assignOp o} {expr t} {expr v})"
    | .await a => s!"(await {expr a})"
    | .sequence l r => s!"(seq {expr l} {expr r})"

  def element : Element → String
    | .expr e => expr e
    | .spread e => s!"(spread {expr e})"

  /-- Each element preceded by a space. -/
  def elements : List Element → String
    | [] => ""
    | e :: es => " " ++ element e ++ elements es

  def optExpr : Option Expr → String
    | none => "_"
    | some e => expr e

  def property : Property → String
    | .init k v => s!"(init {propertyKey k} {expr v})"
    | .shorthand n => s!"(short {name n})"
    | .spread e => s!"(spread {expr e})"

  def properties : List Property → String
    | [] => ""
    | p :: ps => " " ++ property p ++ properties ps

  def arrowBody : ArrowBody → String
    | .expr e => s!"(expr {expr e})"
    | .block ss => "(block" ++ stmts ss ++ ")"

  def function : FunctionDef → String
    | .mk n a ps b => s!"(fn {optName n} {a} {names ps}" ++ stmts b ++ ")"

  def declarators : List Declarator → String
    | [] => ""
    | .mk n i :: ds => s!" ({name n} {optExpr i})" ++ declarators ds

  def stmt : Stmt → String
    | .decl k ds => s!"(decl {varKind k}" ++ declarators ds ++ ")"
    | .function f => function f
    | .expr e => s!"(expr {expr e})"
    | .block b => "(block" ++ stmts b ++ ")"
    | .empty => "(empty)"
    | .ifElse t c a => s!"(if {expr t} {stmt c} {optStmt a})"
    | .whileLoop t b => s!"(while {expr t} {stmt b})"
    | .breakStmt => "(break)"
    | .continueStmt => "(continue)"
    | .returnStmt a => s!"(return {optExpr a})"
    | .throwStmt a => s!"(throw {expr a})"
    | .tryStmt b h f => "(try (block" ++ stmts b ++ ") " ++ handler h ++ " " ++ finalizer f ++ ")"

  def stmts : List Stmt → String
    | [] => ""
    | s :: ss => " " ++ stmt s ++ stmts ss

  def optStmt : Option Stmt → String
    | none => "_"
    | some s => stmt s

  def handler : Option Catch → String
    | none => "_"
    | some (.mk p b) => s!"(catch {optName p} (block" ++ stmts b ++ "))"

  def finalizer : Option (List Stmt) → String
    | none => "_"
    | some b => "(block" ++ stmts b ++ ")"
end

def moduleExportName : ModuleExportName → String
  | .name n => name n
  | .string s => s!"(s {codePoints s})"

/-- Import specifiers in ESTree order: default, then namespace or named.
`import "m"` and `import {} from "m"` both have no specifiers, as in ESTree. -/
def importSpecifiers (d : ImportDecl) : String :=
  let dflt := d.defaultBinding.toList.map fun n => s!" (default {name n})"
  let rest := match d.bindings with
    | some (.namespace n) => [s!" (ns {name n})"]
    | some (.named ss) => ss.map fun s => s!" (spec {moduleExportName s.imported} {name s.localName})"
    | none => []
  String.join (dflt ++ rest)

def moduleItem : ModuleItem → String
  | .stmt s => stmt s
  | .importDecl d => s!"(importdecl {codePoints d.source}" ++ importSpecifiers d ++ ")"
  | .exportDecl (.declaration s) => s!"(export {stmt s})"
  | .exportDecl (.defaultFunction f) => s!"(exportdefault {function f})"
  | .exportDecl (.defaultExpr e) => s!"(exportdefault {expr e})"
  | .exportDecl (.named ss src) =>
    "(exportnamed " ++ (match src with | some s => codePoints s | none => "_") ++
      String.join (ss.map fun s =>
        s!" (spec {moduleExportName s.localName} {moduleExportName s.exported})") ++ ")"
  | .exportDecl (.star e src) =>
    s!"(exportall {match e with | some n => moduleExportName n | none => "_"} {codePoints src})"

/-- The canonical S-expression of a program. -/
def program : Program → String
  | .script b => "(script" ++ stmts b ++ ")"
  | .module b => "(module" ++ String.join (b.map fun i => " " ++ moduleItem i) ++ ")"

end Silmaril.Parse.EcmaScript.Sexp
