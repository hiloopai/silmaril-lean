module

public import Silmaril.Parse.ByteParse.Defs

/-!
# A syntax-only ECMAScript module and script slice

This module implements a deliberately bounded ECMAScript 2025 profile. The
profile is pinned to ECMA-262, 16th edition, tag `es2025`, commit
`84b38ad852ff426795fa29cebc06949027336c64`. Its lexical productions follow
the [lexical grammar](https://tc39.es/ecma262/2025/multipage/ecmascript-language-lexical-grammar.html),
with Script, Module, ImportDeclaration, and ImportCall from the
[scripts and modules](https://tc39.es/ecma262/2025/multipage/ecmascript-language-scripts-and-modules.html)
and [expressions](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html)
chapters.

The profile recognizes the static and dynamic imports needed by the DASL Web
Tiles protocol-loading example. It has no evaluator, host hooks, module
resolution, browser behavior, or rendering semantics. It is not general
ECMAScript coverage. The accepted lexical alphabet is ASCII identifiers,
decimal digit sequences, single- or double-quoted strings without escapes,
whitespace, line/block comments, and the punctuation used below. Semicolons
are required at statement boundaries, so automatic semicolon insertion is
outside this profile.

Unsupported syntax includes Unicode identifiers, escapes and template
literals, regular expressions, non-decimal or separator numeric literals,
operators beyond `=`, classes, functions, arrows, objects and arrays,
destructuring, exports, import assertions/options, namespace imports,
`finally`, and statements outside the constructors below.
-/

@[expose] public section

namespace Silmaril.Parse.EcmaScript

abbrev Bytes := List UInt8

inductive VarKind where
  | const
  | let_
  | var
  deriving Repr

inductive Expr where
  | identifier (name : String)
  | string (value : String)
  | number (spelling : String)
  | dynamicImport (specifier : String)
  | await (value : Expr)
  | member (object : Expr) (property : String)
  | call (callee : Expr) (arguments : List Expr)
  deriving Repr

structure ImportDeclaration where
  defaultBinding : Option String
  namedBindings : List (String × String)
  source : String
  deriving Repr

inductive Statement where
  | variable (kind : VarKind) (name : String) (value : Expr)
  | expression (value : Expr)
  | tryCatch (body : List Statement) (binding : String) (handler : List Statement)
  deriving Repr

structure Script where
  body : List Statement
  deriving Repr

inductive ModuleItem where
  | import_ (declaration : ImportDeclaration)
  | statement (statement : Statement)
  deriving Repr

structure Module where
  body : List ModuleItem
  deriving Repr

namespace Internal

inductive Token where
  | identifier (name : String)
  | keyword (name : String)
  | string (value : String)
  | number (spelling : String)
  | punct (value : Char)
  deriving DecidableEq, Repr

def isSpace (c : Char) : Bool :=
  c == ' ' || c.toNat == 0x09 || c.toNat == 0x0A || c.toNat == 0x0C || c.toNat == 0x0D

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isIdentStart (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_' || c == '$'

def isIdentRest (c : Char) : Bool := isIdentStart c || isDigit c

def keywordToken? (name : String) : Option String :=
  if name == "as" || name == "await" || name == "catch" || name == "const" ||
      name == "from" || name == "import" || name == "let" || name == "try" ||
      name == "var" then some name
  else none

def skipTrivia : Nat → List Char → Option (List Char)
  | 0, _ => none
  | fuel + 1, input =>
      match input with
      | [] => some []
      | c :: rest =>
          if isSpace c then skipTrivia fuel rest
          else if c == '/' then
            match rest with
            | '/' :: tail => skipLine fuel tail
            | '*' :: tail => skipBlock fuel tail
            | _ => some input
          else some input
where
  skipLine : Nat → List Char → Option (List Char)
    | 0, _ => none
    | fuel + 1, input =>
        match input with
        | [] => some []
        | '\n' :: rest => skipTrivia fuel rest
        | _ :: rest => skipLine fuel rest
  skipBlock : Nat → List Char → Option (List Char)
    | 0, _ => none
    | fuel + 1, input =>
        match input with
        | '*' :: '/' :: rest => skipTrivia fuel rest
        | _ :: rest => skipBlock fuel rest
        | [] => none

def stringLiteral (quote : Char) (input : List Char) : Option (String × List Char) :=
  let chars := input.takeWhile fun c => c != quote && c != '\\' && c != '\n' && c != '\r'
  match input.drop chars.length with
  | q :: rest => if q == quote then some (String.ofList chars, rest) else none
  | [] => none

def lex : Nat → List Char → Option (List Token)
  | 0, _ => none
  | fuel + 1, input => do
      let input ← skipTrivia fuel input
      match input with
      | [] => some []
      | c :: rest =>
          if isIdentStart c then
            let tailChars := rest.takeWhile isIdentRest
            let chars := c :: tailChars
            let tail := rest.drop tailChars.length
            let name := String.ofList chars
            let token := (keywordToken? name).map Token.keyword |>.getD (.identifier name)
            let tokens ← lex fuel tail
            some (token :: tokens)
          else if isDigit c then
            let tailChars := rest.takeWhile isDigit
            let chars := c :: tailChars
            let tail := rest.drop tailChars.length
            let tokens ← lex fuel tail
            some (Token.number (String.ofList chars) :: tokens)
          else if c == '\'' || c == '"' then
            let (value, tail) ← stringLiteral c rest
            let tokens ← lex fuel tail
            some (Token.string value :: tokens)
          else if c == '(' || c == ')' || c == '{' || c == '}' || c == ';' ||
              c == ',' || c == '.' || c == '=' then
            let tokens ← lex fuel rest
            some (Token.punct c :: tokens)
          else none

abbrev TokenParser (α : Type) := List Token → Option (α × List Token)

def pure {α : Type} (value : α) : TokenParser α := fun input => some (value, input)

def token? (expected : Token) : TokenParser Unit := fun input =>
  match input with
  | token :: rest => if token = expected then some ((), rest) else none
  | [] => none

def identifier? : TokenParser String := fun input =>
  match input with
  | .identifier name :: rest => some (name, rest)
  | _ => none

def string? : TokenParser String := fun input =>
  match input with
  | .string value :: rest => some (value, rest)
  | _ => none

def keyword? (expected : String) : TokenParser Unit := fun input =>
  match input with
  | .keyword actual :: rest => if actual == expected then some ((), rest) else none
  | _ => none

def punct? (expected : Char) : TokenParser Unit := token? (.punct expected)

mutual
  def expression : Nat → TokenParser Expr
    | 0 => fun _ => none
    | fuel + 1 => fun input => do
        let (head, rest) ← primary fuel input
        suffix fuel head rest

  def primary : Nat → TokenParser Expr
    | 0 => fun _ => none
    | fuel + 1 => fun input =>
        match input with
        | .identifier name :: rest => some (.identifier name, rest)
        | .string value :: rest => some (.string value, rest)
        | .number spelling :: rest => some (.number spelling, rest)
        | .keyword "import" :: rest => do
            let (_, rest) ← punct? '(' rest
            let (specifier, rest) ← string? rest
            let (_, rest) ← punct? ')' rest
            some (.dynamicImport specifier, rest)
        | .keyword "await" :: rest => do
            let (value, rest) ← expression fuel rest
            some (.await value, rest)
        | .punct '(' :: rest => do
            let (value, rest) ← expression fuel rest
            let (_, rest) ← punct? ')' rest
            some (value, rest)
        | _ => none

  def suffix : Nat → Expr → TokenParser Expr
    | 0, value => pure value
    | fuel + 1, value => fun input =>
        match input with
        | .punct '.' :: rest => do
            let (property, rest) ← identifier? rest
            suffix fuel (.member value property) rest
        | .punct '(' :: rest => do
            let (arguments, rest) ← arguments fuel rest
            suffix fuel (.call value arguments) rest
        | _ => some (value, input)

  def arguments : Nat → TokenParser (List Expr)
    | 0 => fun _ => none
    | fuel + 1 => fun input =>
        match input with
        | .punct ')' :: rest => some ([], rest)
        | _ => do
            let (head, rest) ← expression fuel input
            match rest with
            | .punct ',' :: rest =>
                let (tail, rest) ← arguments fuel rest
                some (head :: tail, rest)
            | .punct ')' :: rest => some ([head], rest)
            | _ => none
end

mutual
  def statement : Nat → TokenParser Statement
    | 0 => fun _ => none
    | fuel + 1 => fun input =>
        match input with
        | .keyword "const" :: rest => variableStmt fuel .const rest
        | .keyword "let" :: rest => variableStmt fuel .let_ rest
        | .keyword "var" :: rest => variableStmt fuel .var rest
        | .keyword "try" :: rest => tryCatchStmt fuel rest
        | _ => do
            let (value, rest) ← expression fuel input
            let (_, rest) ← punct? ';' rest
            some (.expression value, rest)

  def variableStmt (fuel : Nat) (kind : VarKind) : TokenParser Statement := fun input => do
    let (name, rest) ← identifier? input
    let (_, rest) ← punct? '=' rest
    let (value, rest) ← expression fuel rest
    let (_, rest) ← punct? ';' rest
    some (.variable kind name value, rest)

  def tryCatchStmt (fuel : Nat) : TokenParser Statement := fun input => do
    let (_, rest) ← punct? '{' input
    let (body, rest) ← statements fuel rest
    let (_, rest) ← punct? '}' rest
    let (_, rest) ← keyword? "catch" rest
    let (_, rest) ← punct? '(' rest
    let (binding, rest) ← identifier? rest
    let (_, rest) ← punct? ')' rest
    let (_, rest) ← punct? '{' rest
    let (handler, rest) ← statements fuel rest
    let (_, rest) ← punct? '}' rest
    some (.tryCatch body binding handler, rest)

  def statements : Nat → TokenParser (List Statement)
    | 0 => fun _ => none
    | fuel + 1 => fun input =>
        match input with
        | .punct '}' :: _ => some ([], input)
        | [] => some ([], [])
        | _ => do
            let (head, rest) ← statement fuel input
            let (tail, rest) ← statements fuel rest
            some (head :: tail, rest)
end

def importDeclaration : Nat → TokenParser ImportDeclaration
  | 0 => fun _ => none
  | fuel + 1 => fun input =>
      match input with
      | .string source :: rest => do
          let (_, rest) ← punct? ';' rest
          some (⟨none, [], source⟩, rest)
      | .identifier defaultBinding :: rest => do
          let (_, rest) ← keyword? "from" rest
          let (source, rest) ← string? rest
          let (_, rest) ← punct? ';' rest
          some (⟨some defaultBinding, [], source⟩, rest)
      | .punct '{' :: rest => do
          let (named, rest) ← namedImports fuel rest
          let (_, rest) ← keyword? "from" rest
          let (source, rest) ← string? rest
          let (_, rest) ← punct? ';' rest
          some (⟨none, named, source⟩, rest)
      | _ => none
where
  namedImports (fuel : Nat) : TokenParser (List (String × String)) :=
    if fuel = 0 then fun _ => none else fun input =>
    match input with
    | .punct '}' :: rest => some ([], rest)
    | _ => do
        let (imported, rest) ← identifier? input
        let (localName, rest) ← match rest with
          | .keyword "as" :: rest => identifier? rest
          | _ => some (imported, rest)
        match rest with
        | .punct ',' :: rest =>
            let (tail, rest) ← namedImports (fuel - 1) rest
            some ((imported, localName) :: tail, rest)
        | .punct '}' :: rest => some ([(imported, localName)], rest)
        | _ => none

def moduleItems : Nat → TokenParser (List ModuleItem)
  | 0 => fun _ => none
  | fuel + 1 => fun input =>
      match input with
      | [] => some ([], [])
      | .keyword "import" :: rest => do
          let (declaration, rest) ← importDeclaration fuel rest
          let (tail, rest) ← moduleItems fuel rest
          some (.import_ declaration :: tail, rest)
      | _ => do
          let (head, rest) ← statement fuel input
          let (tail, rest) ← moduleItems fuel rest
          some (.statement head :: tail, rest)

def parseTokens {α : Type} (parse : Nat → TokenParser α) (tokens : List Token) : Option α := do
  let (value, rest) ← parse (tokens.length + 1) tokens
  if rest.isEmpty then some value else none

def fromText {α : Type} (parse : Nat → TokenParser α) (text : String) : Option α := do
  let tokens ← lex (text.toList.length + 1) text.toList
  parseTokens parse tokens

def byteParser {α : Type} (parse : Nat → TokenParser α) : Silmaril.Parse.ByteParse.Parser α :=
  fun input stop pos =>
    let window := input.extract pos stop
    match String.fromUTF8? window with
    | none => .err ⟨pos, .utf8⟩
    | some text =>
        match fromText parse text with
        | some value => .ok value stop
        | none => .err ⟨pos, .other "ECMAScript syntax profile"⟩

end Internal

def scriptParser : Silmaril.Parse.ByteParse.Parser Script :=
  Internal.byteParser (fun fuel input => do
    let (body, rest) ← Internal.statements fuel input
    some (⟨body⟩, rest))

def moduleParser : Silmaril.Parse.ByteParse.Parser Module :=
  Internal.byteParser (fun fuel input => do
    let (body, rest) ← Internal.moduleItems fuel input
    some (⟨body⟩, rest))

def parseScript? (bytes : Bytes) : Option Script :=
  match Silmaril.Parse.ByteParse.runAll scriptParser bytes.toByteArray with
  | .ok script => some script
  | .error _ => none

def parseModule? (bytes : Bytes) : Option Module :=
  match Silmaril.Parse.ByteParse.runAll moduleParser bytes.toByteArray with
  | .ok module => some module
  | .error _ => none

end Silmaril.Parse.EcmaScript
