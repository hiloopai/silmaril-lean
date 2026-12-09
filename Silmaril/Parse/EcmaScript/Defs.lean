module

public import Silmaril.Parse.ByteParse.Defs
public import Silmaril.Parse.EcmaScript.Syntax.Defs
public import Silmaril.Parse.EcmaScript.Lexer.Defs
public import Std.Data.HashSet

/-!
# A byte parser for an ECMAScript Script/Module slice

`parser goal : Silmaril.Parse.ByteParse.Parser Program` reads a whole byte
window as UTF-8 source text and returns its syntax tree (`Syntax.Defs`) under the
goal symbol `Script` or `Module`. It consumes its whole window or fails; there
is no error recovery. `parse? goal bytes` runs it on a complete byte list.

Reference: ECMA-262, 17th edition (ECMAScript 2026, June 2026),
<https://262.ecma-international.org/17.0/>; PDF
<https://ecma-international.org/wp-content/uploads/ECMA-262_17th_edition_june_2026.pdf>,
SHA-256 `c7fd846906e0a10105289d07ecd95bce8ea334b8a223b1e33688265b6ea5c8db`.

The slice was chosen for Web Tiles (<https://dasl.ing/tiles.html>): tile
scripts load protocol modules with a dynamic import inside `try`/`catch`
(<https://dasl.ing/tiles-protocols.html>), for example
`const api = await import('/.well-known/web-tiles/some-protocol.js');`.

## Coverage

Statements and declarations (§14, §15): `var`, `let` and `const` with simple
binding identifiers (`const` requires an initializer); function declarations
and `async function` declarations with simple parameter lists; blocks; the
empty statement; expression statements; `if`/`else`; `while`; unlabelled
`break` and `continue`; `return`; `throw`; `try` with `catch (x)`, `catch` and
`finally`.

Expressions (§13): `this`, identifiers, `null`, `true`, `false`, numeric and
string literals, array literals with spread elements and without holes,
object literals with `IdentifierName`, string and numeric keys, shorthand
properties and spread properties (§13.2.5), function
and `async function` expressions, arrow functions and `async` arrow functions
with simple parameters (concise and block bodies), member access `.name` (any
`IdentifierName`, so `p.catch` and `m.default` work), computed member access,
calls and `new` with and without arguments, with spread arguments (§13.3.8),
optional chains `a?.b`, `a?.[i]`, `a?.(x)` and their continuations (§13.3.9), `import(x)` and `import(x, options)`,
`import.meta` (Module only), all unary operators, prefix and postfix `++`/`--`,
`**` with its unary-operand restriction, every binary operator, `&&`, `||`,
`??` with the rule that `??` does not mix with `&&`/`||` without parentheses,
`?:`, `=` and every compound and logical assignment, `await` (in async
function bodies and at the top level of a Module), and the comma operator.

Modules (§16.2): every `ImportDeclaration` form (default, namespace, named with
`as`, string `ModuleExportName`s, bare `import "m"`) and every
`ExportDeclaration` form except classes: `export *`, `export * as n`,
`export { … }` with or without `from`, exported `var`/`let`/`const`/function
declarations, `export default function` and `export default` expressions.

Automatic semicolon insertion (§12.10) is implemented, including the
`[no LineTerminator here]` restrictions on `return`, `throw`, `break`,
`continue`, postfix `++`/`--`, `async function`, `async` arrows and `=>`.

## Early errors checked

Reserved words (§12.7.2, including the strict-mode words and `await`) as
identifiers; `eval`/`arguments` as binding identifiers or assignment targets;
invalid assignment and update targets (an optional chain is never one);
an optional chain as the callee of `new`; `delete` of an identifier; `return`
outside functions; `break`/`continue` outside loops (and any label, since
labels are outside the slice); `await` outside async functions and Module
top level; duplicate parameters; duplicate `__proto__` properties; duplicate
lexical declarations and lexical/var clashes in blocks, function bodies,
scripts and modules; parameters redeclared lexically; a catch parameter
redeclared lexically in its block; duplicate exported names and exported
bindings that are not declared.

## Profile

Both goals are parsed as strict-mode code. For the Module goal this is
ECMA-262's own rule. For the Script goal it is a restriction: `let`,
`yield`, `static`, the other strict reserved words and `await` are not
accepted as identifiers, function declarations are not accepted directly in
`if` bodies, and Annex B HTML-like comments are rejected. Every accepted
Script is therefore valid both as sloppy and as strict code, with the same tree.

## Outside the slice (rejected, not mis-parsed)

Classes, generators and `yield`, destructuring, default and rest parameters,
holes, getters, setters and methods in object literals, computed keys,
template literals (so also tagged templates in optional chains), regular
expression literals, labels, `for`, `do`/`while`, `switch`, `with`, `debugger`, `new.target`,
`new import.meta`,
`super`, import attributes (`with { … }`), non-ASCII identifiers. Each of these
gives an error; none is silently given another meaning.
-/

@[expose] public section

namespace Silmaril.Parse.EcmaScript

open Silmaril.Parse.ByteParse (Error Kind)

namespace Internal

/-- `ReservedWord` (§12.7.2), the strict-mode future reserved words, and
`await`, which this slice never accepts as an identifier. -/
def reservedWords : List String :=
  ["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default",
   "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for",
   "function", "if", "import", "in", "instanceof", "new", "null", "return", "super",
   "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while", "with",
   "yield", "implements", "interface", "let", "package", "private", "protected", "public",
   "static"]

def isReserved (n : String) : Bool := reservedWords.contains n

/-- Names that strict code may not bind or assign. -/
def isRestricted (n : String) : Bool := n == "eval" || n == "arguments"

/-! ## Static names of declarations (§8.2) -/

def declaratorNames (ds : List Declarator) : List String :=
  ds.map fun | .mk n _ => n

def functionName : FunctionDef → List String
  | .mk (some n) _ _ _ => [n]
  | .mk none _ _ _ => []

mutual
  /-- `VarDeclaredNames` of a statement: `var` declarations, not crossing
  function boundaries. -/
  def varNamesStmt : Stmt → List String
    | .decl .varDecl ds => declaratorNames ds
    | .block b => varNamesList b
    | .ifElse _ c a => varNamesStmt c ++ varNamesOpt a
    | .whileLoop _ b => varNamesStmt b
    | .tryStmt b h f => varNamesList b ++ varNamesCatch h ++ varNamesOptList f
    | _ => []

  def varNamesList : List Stmt → List String
    | [] => []
    | s :: ss => varNamesStmt s ++ varNamesList ss

  def varNamesOpt : Option Stmt → List String
    | none => []
    | some s => varNamesStmt s

  def varNamesOptList : Option (List Stmt) → List String
    | none => []
    | some ss => varNamesList ss

  def varNamesCatch : Option Catch → List String
    | none => []
    | some (.mk _ b) => varNamesList b
end

/-- `let`/`const` names declared directly in a statement list. -/
def lexicalDeclNames (body : List Stmt) : List String :=
  body.flatMap fun
    | .decl .letDecl ds | .decl .constDecl ds => declaratorNames ds
    | _ => []

/-- Function declaration names declared directly in a statement list. -/
def functionDeclNames (body : List Stmt) : List String :=
  body.flatMap fun
    | .function f => functionName f
    | _ => []

/-- No name occurs twice (a hash set, so linear in the number of names). -/
def dupFree (l : List String) : Bool :=
  (l.foldl (fun (acc : Option (Std.HashSet String)) n => acc.bind fun seen =>
    if seen.contains n then none else some (seen.insert n)) (some {})).isSome

/-- No name of `a` occurs in `b`. -/
def disjoint (a b : List String) : Bool :=
  let bs : Std.HashSet String := Std.HashSet.ofList b
  a.all fun x => !bs.contains x

/-- Block early errors (§14.2.1): in a block, function declarations are
lexical. -/
def blockScopeOk (body : List Stmt) : Bool :=
  let lex := lexicalDeclNames body ++ functionDeclNames body
  dupFree lex && disjoint lex (varNamesList body)

/-- Function body and Script early errors (§15.2.1, §16.1.1): at top level,
function declarations are var-scoped. -/
def functionScopeOk (params : List String) (body : List Stmt) : Bool :=
  let lex := lexicalDeclNames body
  dupFree lex && disjoint lex (varNamesList body ++ functionDeclNames body) &&
    disjoint params lex

/-! ## Module early errors (§16.2.1.1) -/

def importBoundNames (d : ImportDecl) : List String :=
  d.defaultBinding.toList ++
    match d.bindings with
    | some (.namespace n) => [n]
    | some (.named specs) => specs.map (·.localName)
    | none => []

/-- Names a declaration statement binds, split into lexical and var names. -/
def stmtBoundNames (lexicalFunctions : Bool) : Stmt → List String × List String
  | .decl .varDecl ds => ([], declaratorNames ds)
  | .decl _ ds => (declaratorNames ds, [])
  | .function f => if lexicalFunctions then (functionName f, []) else ([], functionName f)
  | s => ([], varNamesStmt s)

def moduleLexNames (items : List ModuleItem) : List String :=
  items.flatMap fun
    | .importDecl d => importBoundNames d
    | .exportDecl (.declaration s) | .stmt s => (stmtBoundNames true s).1
    | .exportDecl (.defaultFunction f) => functionName f
    | _ => []

def moduleVarNames (items : List ModuleItem) : List String :=
  items.flatMap fun
    | .exportDecl (.declaration s) | .stmt s => (stmtBoundNames true s).2
    | _ => []

def exportedNames (items : List ModuleItem) : List String :=
  items.flatMap fun
    | .exportDecl (.declaration s) =>
      let (l, v) := stmtBoundNames true s
      l ++ v
    | .exportDecl (.defaultFunction _) | .exportDecl (.defaultExpr _) => ["default"]
    | .exportDecl (.named specs _) => specs.map (·.exported.value)
    | .exportDecl (.star (some n) _) => [n.value]
    | _ => []

/-- Local names referenced by `export { … }` without `from`. -/
def exportedBindings (items : List ModuleItem) : List String :=
  items.flatMap fun
    | .exportDecl (.named specs none) => specs.map (·.localName.value)
    | _ => []

def moduleScopeOk (items : List ModuleItem) : Bool :=
  let lex := moduleLexNames items
  let var := moduleVarNames items
  dupFree lex && disjoint lex var && dupFree (exportedNames items) &&
    (let declared : Std.HashSet String := Std.HashSet.ofList (lex ++ var)
     (exportedBindings items).all declared.contains)

/-- At most one `__proto__: value` property (§13.2.5.1). -/
def protoOk (props : List Property) : Bool :=
  (props.filter fun
    | .init (.name "__proto__") _ | .init (.string "__proto__") _ => true
    | _ => false).length ≤ 1

/-- Simple assignment targets (`AssignmentTargetType` is `simple`, §13.15.1). -/
def isSimpleTarget : Expr → Bool
  | .ident n => !isRestricted n
  | .member .. | .index .. => true
  | _ => false

/-! ## Token-level parser state -/

structure Ctx where
  toks : Array Token
  goal : Goal
  /-- Byte offset of the end of input, for errors there. -/
  endPos : Nat
  awaitOk : Bool
  returnOk : Bool
  loopOk : Bool

abbrev P := ReaderT Ctx (StateT Nat (Except Error))

def cur : P (Option Token) := do return (← read).toks[← get]?

def peekAt (k : Nat) : P (Option Token) := do return (← read).toks[(← get) + k]?

def advance : P Unit := modify (· + 1)

def errAt {α : Type} (msg : String) : P α := do
  let c ← read
  let pos := match c.toks[← get]? with
    | some t => t.pos
    | none => c.endPos
  throw ⟨pos, .other s!"ECMAScript: {msg}"⟩

def depthErr {α : Type} : P α := do
  let c ← read
  let pos := match c.toks[← get]? with
    | some t => t.pos
    | none => c.endPos
  throw ⟨pos, .depth⟩

def isPunct (t : Option Token) (s : String) : Bool :=
  match t with
  | some ⟨.punct p, _, _⟩ => p == s
  | _ => false

def isName (t : Option Token) (s : String) : Bool :=
  match t with
  | some ⟨.name n, _, _⟩ => n == s
  | _ => false

def hasNewline (t : Option Token) : Bool :=
  match t with
  | some tok => tok.newlineBefore
  | none => false

def eatPunct (s : String) : P Bool := do
  if isPunct (← cur) s then advance; return true else return false

def expectPunct (s : String) : P Unit := do
  if isPunct (← cur) s then advance else errAt s!"expected '{s}'"

def expectName (s : String) : P Unit := do
  if isName (← cur) s then advance else errAt s!"expected '{s}'"

/-- A semicolon, or an automatically inserted one (§12.10.1): before `}`, at
the end of input, or before a token on a new line. -/
def semicolon : P Unit := do
  let t ← cur
  if isPunct t ";" then advance
  else if t.isNone || isPunct t "}" || hasNewline t then pure ()
  else errAt "expected ';'"

/-- Any `IdentifierName`. -/
def identifierName : P String := do
  match ← cur with
  | some ⟨.name n, _, _⟩ => advance; return n
  | _ => errAt "expected a name"

/-- A `BindingIdentifier` in strict code. -/
def bindingIdent : P String := do
  match ← cur with
  | some ⟨.name n, _, _⟩ =>
    if isReserved n then errAt s!"reserved word '{n}' cannot be bound"
    else if isRestricted n then errAt s!"'{n}' cannot be bound in strict code"
    else advance; return n
  | _ => errAt "expected an identifier"

/-- A string literal. -/
def stringLit : P String := do
  match ← cur with
  | some ⟨.string s, _, _⟩ => advance; return s
  | _ => errAt "expected a string literal"

/-- A `ModuleExportName`. -/
def moduleExportName : P ModuleExportName := do
  match ← cur with
  | some ⟨.name n, _, _⟩ => advance; return .name n
  | some ⟨.string s, _, _⟩ => advance; return .string s
  | _ => errAt "expected a name or string"

/-- Parameters `( a, b, )` (simple, without duplicates), after which the
position is past `)`. -/
def params : P (List String) := do
  expectPunct "("
  let rec loop : Nat → List String → P (List String)
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct ")" then return acc.reverse
      let n ← bindingIdent
      if acc.contains n then errAt s!"duplicate parameter '{n}'"
      if ← eatPunct "," then loop fuel (n :: acc)
      else do expectPunct ")"; return (n :: acc).reverse
  loop ((← read).toks.size + 1) []

/-! ## Arrow function heads (§15.3)

An arrow head is recognised by looking ahead over tokens: `x =>`,
`( a, b, ) =>`, `async x =>` or `async ( … ) =>`, with the line-terminator
restrictions. Only after `=>` is the arrow committed; otherwise the same tokens
are parsed as an ordinary expression. -/

def nameAt (toks : Array Token) (i : Nat) : Option String :=
  match toks[i]? with
  | some ⟨.name n, _, _⟩ => some n
  | _ => none

def punctAt (toks : Array Token) (i : Nat) (s : String) : Bool := isPunct toks[i]? s

def noNewlineAt (toks : Array Token) (i : Nat) : Bool := !hasNewline toks[i]?

/-- Scan `a, b, )` from index `i`; the index of `)`. -/
def scanParams (toks : Array Token) : Nat → Nat → Bool → Option Nat
  | 0, _, _ => none
  | fuel + 1, i, afterName =>
    if punctAt toks i ")" then some i
    else if afterName then
      if punctAt toks i "," then scanParams toks fuel (i + 1) false else none
    else match nameAt toks i with
      | some _ => scanParams toks fuel (i + 1) true
      | none => none

/-- An arrow head at `i`: whether it is async, the index of the parameters'
start (a name or `(`) and the index after `=>`. -/
def arrowHeadAt (toks : Array Token) (i : Nat) : Option (Bool × Nat × Nat) :=
  let plain (j : Nat) : Option (Nat × Nat) :=
    if punctAt toks j "(" then
      match scanParams toks (toks.size + 1) (j + 1) false with
      | some k =>
        if punctAt toks (k + 1) "=>" && noNewlineAt toks (k + 1) then some (j, k + 2) else none
      | none => none
    else match nameAt toks j with
      | some _ =>
        if punctAt toks (j + 1) "=>" && noNewlineAt toks (j + 1) then some (j, j + 2) else none
      | none => none
  let asyncHead :=
    if nameAt toks i == some "async" && noNewlineAt toks (i + 1) then
      (plain (i + 1)).map fun (j, k) => (true, j, k)
    else none
  match asyncHead with
  | some h => some h
  | none => (plain i).map fun (j, k) => (false, j, k)

/-- Re-read the parameters of a committed arrow head with full checks. -/
def arrowParams : P (List String) := do
  if isPunct (← cur) "(" then params
  else do let n ← bindingIdent; return [n]

/-! ## Operators -/

def binaryOpOf (t : Option Token) : Option (BinaryOp × Nat) :=
  match t with
  | some ⟨.punct p, _, _⟩ =>
    match p with
    | "|" => some (.bitOr, 1) | "^" => some (.bitXor, 2) | "&" => some (.bitAnd, 3)
    | "==" => some (.eq, 4) | "!=" => some (.ne, 4)
    | "===" => some (.strictEq, 4) | "!==" => some (.strictNe, 4)
    | "<" => some (.lt, 5) | ">" => some (.gt, 5) | "<=" => some (.le, 5) | ">=" => some (.ge, 5)
    | "<<" => some (.shl, 6) | ">>" => some (.sar, 6) | ">>>" => some (.shr, 6)
    | "+" => some (.add, 7) | "-" => some (.sub, 7)
    | "*" => some (.mul, 8) | "/" => some (.div, 8) | "%" => some (.mod, 8)
    | _ => none
  | some ⟨.name "instanceof", _, _⟩ => some (.instanceof, 5)
  | some ⟨.name "in", _, _⟩ => some (.inOp, 5)
  | _ => none

def assignOpOf (t : Option Token) : Option AssignOp :=
  match t with
  | some ⟨.punct p, _, _⟩ =>
    match p with
    | "=" => some .assign | "*=" => some .mul | "/=" => some .div | "%=" => some .mod
    | "+=" => some .add | "-=" => some .sub | "<<=" => some .shl | ">>=" => some .sar
    | ">>>=" => some .shr | "&=" => some .bitAnd | "^=" => some .bitXor | "|=" => some .bitOr
    | "**=" => some .exp | "&&=" => some .and | "||=" => some .or | "??=" => some .coalesce
    | _ => none
  | _ => none

def unaryOpOf (t : Option Token) : Option UnaryOp :=
  match t with
  | some ⟨.punct "-", _, _⟩ => some .neg
  | some ⟨.punct "+", _, _⟩ => some .plus
  | some ⟨.punct "!", _, _⟩ => some .not
  | some ⟨.punct "~", _, _⟩ => some .bitNot
  | some ⟨.name "typeof", _, _⟩ => some .typeof
  | some ⟨.name "void", _, _⟩ => some .void
  | some ⟨.name "delete", _, _⟩ => some .delete
  | _ => none

def updateOpOf (t : Option Token) : Option UpdateOp :=
  if isPunct t "++" then some .inc else if isPunct t "--" then some .dec else none

/-- `async function` with no line terminator in between. -/
def isAsyncFunction : P Bool := do
  let t ← cur
  let u ← peekAt 1
  return isName t "async" && isName u "function" && !hasNewline u

def inFunction {α : Type} (isAsync : Bool) (act : P α) : P α :=
  withReader (fun c => { c with awaitOk := isAsync, returnOk := true, loopOk := false }) act

/-! ## Recursive descent

Every function takes a fuel argument that bounds the recursion depth; the entry
point supplies enough fuel for any input (a constant times the token count).
-/

mutual
  /-- `Expression` (comma-separated). -/
  def expression : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      let e ← assignment fuel
      sequenceLoop fuel e

  def sequenceLoop : Nat → Expr → P Expr
    | 0, _ => depthErr
    | fuel + 1, e => do
      if ← eatPunct "," then
        let r ← assignment fuel
        sequenceLoop fuel (.sequence e r)
      else return e

  /-- `AssignmentExpression` (§13.15), including arrow functions. -/
  def assignment : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      match arrowHeadAt (← read).toks (← get) with
      | some (isAsync, start, after) =>
        set start
        let ps ← arrowParams
        set after
        arrowBody fuel isAsync ps
      | none =>
        let lhs ← conditional fuel
        match assignOpOf (← cur) with
        | some op =>
          unless isSimpleTarget lhs do errAt "invalid assignment target"
          advance
          let rhs ← assignment fuel
          return .assign op lhs rhs
        | none => return lhs

  def arrowBody : Nat → Bool → List String → P Expr
    | 0, _, _ => depthErr
    | fuel + 1, isAsync, ps => inFunction isAsync do
      if isPunct (← cur) "{" then
        let body ← functionBody fuel ps
        return .arrow isAsync ps (.block body)
      else
        let e ← assignment fuel
        return .arrow isAsync ps (.expr e)

  /-- `ConditionalExpression` (§13.14). -/
  def conditional : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      let test ← shortCircuit fuel
      if ← eatPunct "?" then
        let c ← assignment fuel
        expectPunct ":"
        let a ← assignment fuel
        return .conditional test c a
      else return test

  /-- `ShortCircuitExpression` (§13.13): a `LogicalORExpression` or a
  `CoalesceExpression`, never both without parentheses. -/
  def shortCircuit : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      let first ← binary fuel 1
      if isPunct (← cur) "??" then coalesceLoop fuel first
      else
        let a ← andLoop fuel first
        orLoop fuel a

  def coalesceLoop : Nat → Expr → P Expr
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct "??" then
        let r ← binary fuel 1
        coalesceLoop fuel (.logical .coalesce acc r)
      else return acc

  def andLoop : Nat → Expr → P Expr
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct "&&" then
        let r ← binary fuel 1
        andLoop fuel (.logical .and acc r)
      else return acc

  def orLoop : Nat → Expr → P Expr
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct "||" then
        let r ← binary fuel 1
        let r ← andLoop fuel r
        orLoop fuel (.logical .or acc r)
      else return acc

  /-- Binary operators of precedence at least `minPrec`, from `|` (1) to the
  multiplicative operators (8), by precedence climbing. -/
  def binary : Nat → Nat → P Expr
    | 0, _ => depthErr
    | fuel + 1, minPrec => do
      let left ← exponentiation fuel
      binaryLoop fuel minPrec left

  def binaryLoop : Nat → Nat → Expr → P Expr
    | 0, _, _ => depthErr
    | fuel + 1, minPrec, left => do
      match binaryOpOf (← cur) with
      | some (op, p) =>
        if minPrec ≤ p then
          advance
          let right ← binary fuel (p + 1)
          binaryLoop fuel minPrec (.binary op left right)
        else return left
      | none => return left

  /-- `ExponentiationExpression` (§13.6): `UnaryExpression`, or
  `UpdateExpression ** ExponentiationExpression`. -/
  def exponentiation : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      let t ← cur
      if (unaryOpOf t).isSome || isName t "await" then unary fuel
      else
        let base ← update fuel
        if ← eatPunct "**" then
          let e ← exponentiation fuel
          return .binary .exp base e
        else return base

  /-- `UnaryExpression` (§13.5) and `AwaitExpression` (§15.8). -/
  def unary : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      let t ← cur
      match unaryOpOf t with
      | some op =>
        advance
        let arg ← unary fuel
        if op == .delete then
          if let .ident _ := arg then errAt "delete of an identifier in strict code"
        return .unary op arg
      | none =>
        if isName t "await" then
          unless (← read).awaitOk do errAt "'await' is only valid in async functions and modules"
          advance
          let arg ← unary fuel
          return .await arg
        else update fuel

  /-- `UpdateExpression` (§13.4). -/
  def update : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      match updateOpOf (← cur) with
      | some op =>
        advance
        let arg ← unary fuel
        unless isSimpleTarget arg do errAt "invalid update target"
        return .update op true arg
      | none =>
        let e ← leftHandSide fuel
        let t ← cur
        match updateOpOf t with
        | some op =>
          if hasNewline t then return e
          unless isSimpleTarget e do errAt "invalid update target"
          advance
          return .update op false e
        | none => return e

  /-- `LeftHandSideExpression` (§13.3): `new`, calls, member access. -/
  def leftHandSide : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      let t ← cur
      let base ←
        if isName t "new" then newExpr fuel
        else if isName t "import" then importExpr fuel
        else primary fuel
      suffixLoop fuel true false base

  /-- Member accesses, calls (when `allowCall`) and optional-chain links after
  `e`. `chained` records that a `?.` has been seen: the whole run of links
  is then one `OptionalExpression` (§13.3.9) and is wrapped in
  `optionalChain` when it ends. A `?.` is never allowed in the callee of
  `new` (`allowCall = false`). -/
  def suffixLoop : Nat → Bool → Bool → Expr → P Expr
    | 0, _, _, _ => depthErr
    | fuel + 1, allowCall, chained, e => do
      let t ← cur
      if isPunct t "." then
        advance
        let n ← identifierName
        suffixLoop fuel allowCall chained (.member e n)
      else if isPunct t "[" then
        advance
        let i ← expression fuel
        expectPunct "]"
        suffixLoop fuel allowCall chained (.index e i)
      else if allowCall && isPunct t "(" then
        let args ← arguments fuel
        suffixLoop fuel allowCall chained (.call e args)
      else if isPunct t "?." then
        unless allowCall do errAt "an optional chain cannot be the callee of 'new'"
        advance
        let u ← cur
        if isPunct u "(" then
          let args ← arguments fuel
          suffixLoop fuel allowCall true (.optionalCall e args)
        else if isPunct u "[" then
          advance
          let i ← expression fuel
          expectPunct "]"
          suffixLoop fuel allowCall true (.optionalIndex e i)
        else
          let n ← identifierName
          suffixLoop fuel allowCall true (.optionalMember e n)
      else return if chained then .optionalChain e else e

  /-- `new MemberExpression Arguments?` (§13.3.5). -/
  def newExpr : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      advance
      if isPunct (← cur) "." then errAt "new.target is outside this slice"
      let t ← cur
      let inner ←
        if isName t "new" then newExpr fuel
        else if isName t "import" then
          if isPunct (← peekAt 1) "." then errAt "new import.meta is outside this slice"
          else errAt "an import call cannot follow 'new'"
        else primary fuel
      let inner ← suffixLoop fuel false false inner
      if isPunct (← cur) "(" then
        let args ← arguments fuel
        return .new inner args
      else return .new inner []

  /-- `ImportCall` (§13.3.10) and `import.meta` (§13.3.12). -/
  def importExpr : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      advance
      if ← eatPunct "(" then
        let spec ← assignment fuel
        if ← eatPunct "," then
          if ← eatPunct ")" then return .importCall spec none
          let opts ← assignment fuel
          let _ ← eatPunct ","
          expectPunct ")"
          return .importCall spec (some opts)
        else
          expectPunct ")"
          return .importCall spec none
      else if ← eatPunct "." then
        expectName "meta"
        unless (← read).goal == .module do errAt "import.meta is only valid in modules"
        return .importMeta
      else errAt "expected '(' or '.' after 'import'"

  /-- `Arguments`, with spread, trailing comma allowed (§13.3.8). -/
  def arguments : Nat → P (List Element)
    | 0 => depthErr
    | fuel + 1 => do
      expectPunct "("
      argumentsLoop fuel []

  /-- An argument or array element: `AssignmentExpression` or
  `... AssignmentExpression`. -/
  def element : Nat → P Element
    | 0 => depthErr
    | fuel + 1 => do
      if ← eatPunct "..." then
        let a ← assignment fuel
        return .spread a
      let a ← assignment fuel
      return .expr a

  def argumentsLoop : Nat → List Element → P (List Element)
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct ")" then return acc.reverse
      let a ← element fuel
      if ← eatPunct "," then argumentsLoop fuel (a :: acc)
      else
        expectPunct ")"
        return (a :: acc).reverse

  /-- `PrimaryExpression` (§13.2). -/
  def primary : Nat → P Expr
    | 0 => depthErr
    | fuel + 1 => do
      match ← cur with
      | none => errAt "unexpected end of input"
      | some ⟨.number s, _, _⟩ => advance; return .number s
      | some ⟨.string s, _, _⟩ => advance; return .string s
      | some ⟨.name n, _, _⟩ =>
        if n == "this" then advance; return .thisExpr
        else if n == "null" then advance; return .null
        else if n == "true" then advance; return .bool true
        else if n == "false" then advance; return .bool false
        else if n == "function" then
          let f ← function fuel false false
          return .function f
        else if ← isAsyncFunction then
          advance
          let f ← function fuel true false
          return .function f
        else if isReserved n then errAt s!"unexpected reserved word '{n}'"
        else advance; return .ident n
      | some ⟨.punct "(", _, _⟩ =>
        advance
        let e ← expression fuel
        expectPunct ")"
        return e
      | some ⟨.punct "[", _, _⟩ =>
        advance
        arrayLoop fuel []
      | some ⟨.punct "{", _, _⟩ =>
        advance
        let props ← objectLoop fuel []
        unless protoOk props do errAt "duplicate __proto__ property"
        return .object props
      | some _ => errAt "unexpected token"

  def arrayLoop : Nat → List Element → P Expr
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct "]" then return .array acc.reverse
      if isPunct (← cur) "," then errAt "array holes are outside this slice"
      let e ← element fuel
      if ← eatPunct "," then arrayLoop fuel (e :: acc)
      else
        expectPunct "]"
        return .array (e :: acc).reverse

  def objectLoop : Nat → List Property → P (List Property)
    | 0, _ => depthErr
    | fuel + 1, acc => do
      if ← eatPunct "}" then return acc.reverse
      let prop ← keyedOrSpread fuel
      if ← eatPunct "," then objectLoop fuel (prop :: acc)
      else
        expectPunct "}"
        return (prop :: acc).reverse

  /-- One `PropertyDefinition`: `... e`, `key: value` or a shorthand name. -/
  def keyedOrSpread : Nat → P Property
    | 0 => depthErr
    | fuel + 1 => do
      if ← eatPunct "..." then
        let v ← assignment fuel
        return .spread v
      let key ← match ← cur with
        | some ⟨.name n, _, _⟩ => do advance; pure (PropertyKey.name n)
        | some ⟨.string s, _, _⟩ => do advance; pure (PropertyKey.string s)
        | some ⟨.number s, _, _⟩ => do advance; pure (PropertyKey.number s)
        | _ => errAt "computed keys and methods are outside this slice"
      if ← eatPunct ":" then
        let v ← assignment fuel
        return .init key v
      match key with
      | .name n =>
        let t ← cur
        if isPunct t "," || isPunct t "}" then
          if isReserved n then errAt s!"reserved word '{n}' as a shorthand property"
          else return .shorthand n
        else errAt "methods, getters and setters are outside this slice"
      | _ => errAt "expected ':'"

  /-- A function declaration or expression, at `function`. -/
  def function : Nat → Bool → Bool → P FunctionDef
    | 0, _, _ => depthErr
    | fuel + 1, isAsync, nameRequired => do
      expectName "function"
      if isPunct (← cur) "*" then errAt "generators are outside this slice"
      let name ←
        if isPunct (← cur) "(" then
          if nameRequired then errAt "a function declaration needs a name" else pure none
        else some <$> bindingIdent
      let ps ← params
      let body ← inFunction isAsync (functionBody fuel ps)
      return .mk name isAsync ps body

  /-- `{ FunctionBody }`, with function-body early errors. -/
  def functionBody : Nat → List String → P (List Stmt)
    | 0, _ => depthErr
    | fuel + 1, ps => do
      expectPunct "{"
      let body ← statementList fuel []
      unless functionScopeOk ps body do errAt "duplicate or conflicting declaration"
      expectPunct "}"
      return body

  /-- `StatementList`, up to `}` or the end of input (not consumed). -/
  def statementList : Nat → List Stmt → P (List Stmt)
    | 0, _ => depthErr
    | fuel + 1, acc => do
      let t ← cur
      if t.isNone || isPunct t "}" then return acc.reverse
      let s ← statementListItem fuel
      statementList fuel (s :: acc)

  /-- `StatementListItem`: a statement or a declaration. -/
  def statementListItem : Nat → P Stmt
    | 0 => depthErr
    | fuel + 1 => do
      let t ← cur
      if isName t "function" then
        let f ← function fuel false true
        return .function f
      else if ← isAsyncFunction then
        advance
        let f ← function fuel true true
        return .function f
      else if isName t "let" then varDecl fuel .letDecl
      else if isName t "const" then varDecl fuel .constDecl
      else if isName t "class" then errAt "classes are outside this slice"
      else statement fuel

  /-- `{ StatementList }`, with block early errors. -/
  def block : Nat → P (List Stmt)
    | 0 => depthErr
    | fuel + 1 => do
      expectPunct "{"
      let body ← statementList fuel []
      unless blockScopeOk body do errAt "duplicate or conflicting declaration"
      expectPunct "}"
      return body

  /-- A declaration list after `var`, `let` or `const`, then `;`. -/
  def varDecl : Nat → VarKind → P Stmt
    | 0, _ => depthErr
    | fuel + 1, kind => do
      advance
      let ds ← declarators fuel kind []
      semicolon
      return .decl kind ds

  def declarators : Nat → VarKind → List Declarator → P (List Declarator)
    | 0, _, _ => depthErr
    | fuel + 1, kind, acc => do
      let n ← bindingIdent
      let init ←
        if ← eatPunct "=" then some <$> assignment fuel
        else if kind == .constDecl then errAt "a const declaration needs an initializer"
        else pure none
      let acc := .mk n init :: acc
      if ← eatPunct "," then declarators fuel kind acc else return acc.reverse

  /-- `Statement` (§14): no declarations except `var`. -/
  def statement : Nat → P Stmt
    | 0 => depthErr
    | fuel + 1 => do
      let t ← cur
      if isPunct t "{" then
        let b ← block fuel
        return .block b
      else if isPunct t ";" then advance; return .empty
      else if isName t "var" then varDecl fuel .varDecl
      else if isName t "if" then
        advance
        expectPunct "("
        let test ← expression fuel
        expectPunct ")"
        let c ← statement fuel
        if isName (← cur) "else" then
          advance
          let a ← statement fuel
          return .ifElse test c (some a)
        else return .ifElse test c none
      else if isName t "while" then
        advance
        expectPunct "("
        let test ← expression fuel
        expectPunct ")"
        let body ← withReader (fun c => { c with loopOk := true }) (statement fuel)
        return .whileLoop test body
      else if isName t "break" || isName t "continue" then
        unless (← read).loopOk do errAt "break or continue outside a loop"
        advance
        let u ← cur
        if (match u with | some ⟨.name _, false, _⟩ => true | _ => false) then
          errAt "labels are outside this slice"
        semicolon
        return if isName t "break" then .breakStmt else .continueStmt
      else if isName t "return" then
        unless (← read).returnOk do errAt "return outside a function"
        advance
        let u ← cur
        if u.isNone || isPunct u ";" || isPunct u "}" || hasNewline u then
          semicolon
          return .returnStmt none
        let e ← expression fuel
        semicolon
        return .returnStmt (some e)
      else if isName t "throw" then
        advance
        if hasNewline (← cur) then errAt "line terminator after 'throw'"
        let e ← expression fuel
        semicolon
        return .throwStmt e
      else if isName t "try" then
        advance
        let b ← block fuel
        let handler ←
          if isName (← cur) "catch" then do
            advance
            let param ←
              if ← eatPunct "(" then do
                let n ← bindingIdent
                expectPunct ")"
                pure (some n)
              else pure none
            let body ← block fuel
            if param.any (lexicalDeclNames body ++ functionDeclNames body).contains then
              errAt "catch parameter redeclared in its block"
            pure (some (Catch.mk param body))
          else pure none
        let fin ←
          if isName (← cur) "finally" then do advance; some <$> block fuel
          else pure none
        if handler.isNone && fin.isNone then errAt "expected 'catch' or 'finally'"
        return .tryStmt b handler fin
      else if isName t "function" || isName t "let" || isName t "const" ||
          isName t "class" || (← isAsyncFunction) then
        errAt "a declaration is not allowed here"
      else
        let e ← expression fuel
        semicolon
        return .expr e
end

/-! ## Modules -/

/-- `NamedImports` after `{`. -/
def importSpecifiers : Nat → List ImportSpecifier → P (List ImportSpecifier)
  | 0, _ => depthErr
  | fuel + 1, acc => do
    if ← eatPunct "}" then return acc.reverse
    let spec ← match ← cur with
      | some ⟨.name n, _, _⟩ =>
        if isName (← peekAt 1) "as" then do
          advance; advance
          let l ← bindingIdent
          pure { imported := .name n, localName := l }
        else do
          let l ← bindingIdent
          pure { imported := .name l, localName := l }
      | some ⟨.string s, _, _⟩ => do
        advance
        expectName "as"
        let l ← bindingIdent
        pure { imported := .string s, localName := l }
      | _ => errAt "expected an import specifier"
    if ← eatPunct "," then importSpecifiers fuel (spec :: acc)
    else
      expectPunct "}"
      return (spec :: acc).reverse

/-- `ImportDeclaration`, at `import`. -/
def importDecl : P ImportDecl := do
  advance
  if let some ⟨.string s, _, _⟩ ← cur then
    advance
    if isName (← cur) "with" && !hasNewline (← cur) then
      errAt "import attributes are outside this slice"
    semicolon
    return { defaultBinding := none, bindings := none, source := s }
  let fuel := (← read).toks.size + 1
  let defaultBinding ←
    if let some ⟨.name _, _, _⟩ ← cur then some <$> bindingIdent else pure none
  -- After a default binding, a `,` is required before a namespace or named
  -- imports. (Not `isNone || (← eatPunct ",")`: the `←` would run even when
  -- the `||` short-circuits.)
  let more ← if defaultBinding.isNone then pure true else eatPunct ","
  let bindings ←
    if more then
      if ← eatPunct "*" then do
        expectName "as"
        let n ← bindingIdent
        pure (some (ImportBindings.namespace n))
      else if ← eatPunct "{" then do
        let specs ← importSpecifiers fuel []
        pure (some (ImportBindings.named specs))
      else errAt "expected an import clause"
    else pure none
  expectName "from"
  let source ← stringLit
  if isName (← cur) "with" && !hasNewline (← cur) then
    errAt "import attributes are outside this slice"
  semicolon
  return { defaultBinding, bindings, source }

/-- `ExportsList` after `{`. -/
def exportSpecifiers : Nat → List ExportSpecifier → P (List ExportSpecifier)
  | 0, _ => depthErr
  | fuel + 1, acc => do
    if ← eatPunct "}" then return acc.reverse
    let l ← moduleExportName
    let e ← if isName (← cur) "as" then do advance; moduleExportName else pure l
    let spec : ExportSpecifier := { localName := l, exported := e }
    if ← eatPunct "," then exportSpecifiers fuel (spec :: acc)
    else
      expectPunct "}"
      return (spec :: acc).reverse

/-- `ExportDeclaration`, at `export`. -/
def exportDecl (fuel : Nat) : P ExportDecl := do
  advance
  let t ← cur
  if ← eatPunct "*" then
    let exported ←
      if isName (← cur) "as" then do advance; some <$> moduleExportName else pure none
    expectName "from"
    let source ← stringLit
    semicolon
    return .star exported source
  else if ← eatPunct "{" then
    let specs ← exportSpecifiers fuel []
    if isName (← cur) "from" then
      advance
      let source ← stringLit
      semicolon
      return .named specs (some source)
    -- `ReferencedBindings` must be identifiers, not reserved words (§16.2.3.1).
    for s in specs do
      match s.localName with
      | .string _ => errAt "a local export name cannot be a string"
      | .name n => if isReserved n then errAt s!"reserved word '{n}' as an export binding"
    semicolon
    return .named specs none
  else if isName t "var" then return .declaration (← varDecl fuel .varDecl)
  else if isName t "let" then return .declaration (← varDecl fuel .letDecl)
  else if isName t "const" then return .declaration (← varDecl fuel .constDecl)
  else if isName t "function" then return .declaration (.function (← function fuel false true))
  else if ← isAsyncFunction then
    advance
    return .declaration (.function (← function fuel true true))
  else if isName t "default" then
    advance
    let u ← cur
    if isName u "function" then return .defaultFunction (← function fuel false false)
    else if ← isAsyncFunction then
      advance
      return .defaultFunction (← function fuel true false)
    else if isName u "class" then errAt "classes are outside this slice"
    else
      let e ← assignment fuel
      semicolon
      return .defaultExpr e
  else errAt "unsupported export form"

def moduleItems : Nat → List ModuleItem → P (List ModuleItem)
  | 0, _ => depthErr
  | fuel + 1, acc => do
    let t ← cur
    if t.isNone then return acc.reverse
    let u ← peekAt 1
    let item ←
      if isName t "import" && !isPunct u "(" && !isPunct u "." then
        ModuleItem.importDecl <$> importDecl
      else if isName t "export" then ModuleItem.exportDecl <$> exportDecl fuel
      else ModuleItem.stmt <$> statementListItem fuel
    moduleItems fuel (item :: acc)

/-- Parse a token array as a whole `Script` or `Module`. -/
def program (goal : Goal) (endPos : Nat) (toks : Array Token) : Except Error Program :=
  let fuel := 64 * (toks.size + 4)
  let ctx : Ctx :=
    { toks, goal, endPos, awaitOk := goal == .module, returnOk := false, loopOk := false }
  let run : P Program := do
    match goal with
    | .script =>
      let body ← statementList fuel []
      if (← cur).isSome then errAt "unexpected token"
      unless functionScopeOk [] body do errAt "duplicate or conflicting declaration"
      return .script body
    | .module =>
      let items ← moduleItems fuel []
      unless moduleScopeOk items do errAt "duplicate, conflicting or undeclared module name"
      return .module items
  (run.run ctx |>.run 0).map (·.1)

end Internal

/-- Parse source text whose first byte is at offset `base`. -/
def parseText (goal : Goal) (base : Nat) (text : String) : Except Error Program := do
  let toks ← Lexer.tokenize goal base text.toList
  Internal.program goal (base + text.utf8ByteSize) toks

/-- The all-consuming byte parser: the window must be UTF-8 source text of a
`Script` or `Module` in the slice; on success the whole window is consumed. -/
def parser (goal : Goal) : Silmaril.Parse.ByteParse.Parser Program := fun input stop pos =>
  match String.fromUTF8? (input.extract pos stop) with
  | none => .err ⟨pos, .utf8⟩
  | some text =>
    match parseText goal pos text with
    | .ok program => .ok program stop
    | .error e => .err e

/-- Run `parser goal` on a whole byte array. -/
def parse (goal : Goal) (bytes : ByteArray) : Except Error Program :=
  Silmaril.Parse.ByteParse.runAll (parser goal) bytes

/-- Run `parser goal` on a whole byte list. -/
def parse? (goal : Goal) (bytes : List UInt8) : Option Program :=
  match parse goal bytes.toByteArray with
  | .ok program => some program
  | .error _ => none

end Silmaril.Parse.EcmaScript
