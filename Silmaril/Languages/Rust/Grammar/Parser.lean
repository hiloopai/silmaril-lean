module

public import Silmaril.Languages.Rust.Grammar.Rules
public import Silmaril.Languages.Rust.Token.Defs
public import Silmaril.Languages.Rust.Syntax.AssociatedFunction.Defs
public import Silmaril.Languages.Rust.Grammar.Range
public import Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.SimplePath

/-!
# Recursive descent over grouped Rust tokens

The loop fragment accepts plain and labeled `loop`, `while`, `while let`,
and `for`. Each loop uses a brace-delimited body. `break` and `continue` optionally
take a written target. `break` also accepts an optional expression from this
profile. A semicolon, argument comma, group end or input end terminates the
break or its value. In a loop header a following brace group can start the
body, including after a `break` with no value.
Labels and jump targets are unresolved, and break values are unchecked.
The block grammar requires a semicolon before a following statement or tail.

A `while let`, a `for` and an initialized local `let` all use the shared pattern
prefix. It admits `_`, a bare unresolved name,
`mut name`, and comma-separated tuple-struct fields headed by a single identifier.
Fields use the same pattern grammar and any trailing comma is preserved.
`for` retains its existing AST for bare identifiers. A local `let` retains its
named-binding AST for a bare or mutable identifier, with optional type annotation.
Wildcard and tuple-struct statements take an initializer directly after `=` and
end at a written semicolon. Pattern resolution and refutability are unchecked.
A top-level `while let` scrutinee assignment needs parentheses. Qualified, rooted
and generic pattern paths, other binding modifiers, alternatives, let chains,
let-else and labeled blocks are outside the fragment.

The [Rust Reference loop grammar](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions/loop-expr.md)
specifies the label syntax. Rust 1.85.0 Edition 2024 rejects unraw `'_` and
`'static` in label position during parsing and admits both in reference types.
-/

namespace Silmaril.Languages.Rust.Grammar.Parser

private structure Cursor where
  trees : List TokenTree
  eofByte : Nat

private abbrev Parsed (α : Type) := α × Cursor

private def Cursor.span (c : Cursor) : Span :=
  c.trees.head?.elim ⟨c.eofByte, c.eofByte⟩ TokenTree.span

private def diagnostic (code : ErrorCode) (span : Span) (message : String) : Diagnostic :=
  ⟨.parse, code, span, none, message⟩

private def expected (c : Cursor) (what : String) : Diagnostic :=
  diagnostic .expected c.span ("expected " ++ what)

private def exhausted (c : Cursor) : Diagnostic :=
  diagnostic .unsupported c.span "parser recursion budget exhausted"

private def finish (c : Cursor) : Except Diagnostic Unit :=
  if c.trees.isEmpty then .ok ()
  else .error (diagnostic .trailingInput c.span "trailing input")

private def word (text : String) (c : Cursor) : Option (Span × Cursor) :=
  match c.trees with
  | .leaf span (.word spelling) :: rest =>
    if spelling == text then some (span, { c with trees := rest }) else none
  | _ => none

private def punct (ch : Char) (c : Cursor) : Option (Span × Cursor) :=
  match c.trees with
  | .leaf span (.punct candidate _) :: rest =>
    if candidate == ch then some (span, { c with trees := rest }) else none
  | _ => none

private def jointPair (first second : Char) (c : Cursor) : Option (Span × Cursor) :=
  match c.trees with
  | .leaf left (.punct a .joint) :: .leaf right (.punct b _) :: rest =>
    if a == first && b == second then
      some (⟨left.startByte, right.endByte⟩, { c with trees := rest })
    else none
  | _ => none

private def colonColon (c : Cursor) : Option (Span × Cursor) :=
  (splitSimplePathSeparator c.trees).map fun (span, rest) => (span, { c with trees := rest })

private def require {α : Type} (value : Option α) (c : Cursor) (what : String) :
    Except Diagnostic α :=
  match value with
  | some value => .ok value
  | none => .error (expected c what)

private def requirePunct (ch : Char) (c : Cursor) : Except Diagnostic (Parsed Span) :=
  require (punct ch c) c (toString ch)

private def colon (c : Cursor) : Option (Span × Cursor) :=
  if (colonColon c).isSome then none else punct ':' c

private def equals (c : Cursor) : Option (Span × Cursor) :=
  if (jointPair '=' '=' c).isSome || (jointPair '=' '>' c).isSome then none
  else punct '=' c

private def methodDot (c : Cursor) : Option (Span × Cursor) :=
  if (jointPair '.' '.' c).isSome then none else punct '.' c

private def groupTokens (delim : Delimiter) (c : Cursor) : Option (Span × Span × Cursor × Cursor) :=
  match c.trees with
  | .group found openSpan closeSpan children :: rest =>
    if found == delim then
      some (openSpan, closeSpan, ⟨children, closeSpan.startByte⟩, { c with trees := rest })
    else none
  | _ => none

private def group (delim : Delimiter) (c : Cursor) : Option (Span × Cursor × Cursor) :=
  (groupTokens delim c).map fun (openSpan, closeSpan, inside, rest) =>
    (⟨openSpan.startByte, closeSpan.endByte⟩, inside, rest)

private def identifier (c : Cursor) : Except Diagnostic (Parsed Ident) :=
  match c.trees with
  | .leaf span (.word spelling) :: rest =>
    let rawSpelling := rawIdentText spelling
    let raw := rawSpelling.isSome
    let text := rawSpelling.getD spelling
    let forbidden := if raw then isForbiddenRawIdent text else isRust2024Reserved text
    if text.isEmpty || text == "_" || forbidden then .error (expected c "identifier")
    else .ok (⟨span, text, raw⟩, { c with trees := rest })
  | _ => .error (expected c "identifier")

private def isReferenceLifetime (text : String) : Bool :=
  -- The lexer supplies the XID spelling in the grouped word. `_` is the placeholder.
  match rawIdentText text with
  | some name =>
    !name.isEmpty && !name.toList.contains '#' && name != "_" && !isForbiddenRawIdent name
  | none =>
    !text.isEmpty && !text.toList.contains '#' && (text == "static" || !isRust2024Reserved text)

private def lifetimeToken (c : Cursor) : Option (Span × Span × String × Cursor) :=
  match c.trees with
  | .leaf openSpan (.punct '\'' .joint) :: .leaf nameSpan (.word text) :: rest =>
    some (openSpan, nameSpan, text, { c with trees := rest })
  | _ => none

private def lifetime (c : Cursor) : Except Diagnostic (Parsed Lifetime) :=
  match lifetimeToken c with
  | some (openSpan, nameSpan, text, rest) =>
    if isReferenceLifetime text then
      .ok (⟨⟨openSpan.startByte, nameSpan.endByte⟩, text⟩, rest)
    else .error (expected c "reference lifetime")
  | none => .error (expected c "reference lifetime")

private def label (c : Cursor) : Except Diagnostic (Parsed Label) := do
  let (openSpan, nameSpan, text, rest) ← require (lifetimeToken c) c "loop label"
  unless text != "_" && text != "static" && isReferenceLifetime text do
    throw (diagnostic .expected ⟨openSpan.startByte, nameSpan.endByte⟩ "invalid loop label name")
  return (⟨openSpan, nameSpan, text⟩, rest)

private def optionalLabel (c : Cursor) : Except Diagnostic (Option Label × Cursor) := do
  if (punct '\'' c).isNone then return (none, c)
  let (target, rest) ← label c
  return (some target, rest)

private def loopLabel (c : Cursor) : Except Diagnostic (Option LoopLabel × Cursor) := do
  let (name, rest) ← optionalLabel c
  let some name := name | return (none, rest)
  let (colonSpan, rest) ← require (colon rest) rest ": after loop label"
  return (some ⟨name, colonSpan⟩, rest)

private def mutability (c : Cursor) : Mutability × Cursor :=
  match word "mut" c with
  | some (_, rest) => (.mutable, rest)
  | none => (.immutable, c)

-- Commit only on the two unraw words. Otherwise `raw` is an ordinary identifier.
private def rawBorrowModifiers (c : Cursor) : Option (Span × Span × Mutability × Cursor) := do
  let (raw, rest) ← word "raw" c
  if let some (qualifier, rest) := word "const" rest then
    return (raw, qualifier, .immutable, rest)
  let (qualifier, rest) ← word "mut" rest
  return (raw, qualifier, .mutable, rest)

private def binder (c : Cursor) : Except Diagnostic (Parsed Binder) := do
  let (mutability, rest) := mutability c
  let (name, rest) ← identifier rest
  return (⟨⟨c.span.startByte, name.span.endByte⟩, name, mutability⟩, rest)

private def commaList {α : Type} (closed : Cursor → Bool) (separator : String)
    (parse : Cursor → Except Diagnostic (Parsed α)) :
    Nat → Cursor → Except Diagnostic (Parsed (List α))
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if closed c then return ([], c)
    let (item, rest) ← parse c
    if closed rest then return ([item], rest)
    let (_, rest) ← require (punct ',' rest) rest separator
    let (items, rest) ← commaList closed separator parse fuel rest
    return (item :: items, rest)

-- The comma-list parser consumes the separator after this lookahead records its span.
private def withFollowingComma {α : Type} (parse : Cursor → Except Diagnostic (Parsed α))
    (c : Cursor) : Except Diagnostic (Parsed (α × Option Span)) := do
  let (item, rest) ← parse c
  return ((item, (punct ',' rest).map Prod.fst), rest)

private def groupList {α : Type} (parse : Cursor → Except Diagnostic (Parsed α))
    (fuel : Nat) (c : Cursor) : Except Diagnostic (List α) :=
  (commaList (·.trees.isEmpty) "," parse fuel c).map Prod.fst

private def checkPatternPath (c : Cursor) : Except Diagnostic Unit := do
  if (colonColon c).isSome || (punct '<' c).isSome then
    throw (diagnostic .unsupported c.span "pattern paths are limited to a single identifier")

private def parsePattern : Nat → Cursor → Except Diagnostic (Parsed Pattern)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if let some (span, rest) := word "_" c then return (.wildcard span, rest)
    if let some (mutSpan, rest) := word "mut" c then
      let (name, rest) ← identifier rest
      checkPatternPath rest
      return (.mutIdent mutSpan name, rest)
    checkPatternPath c
    let (head, rest) ← identifier c
    checkPatternPath rest
    let some (openParen, closeParen, inside, rest) := groupTokens .paren rest
      | return (.ident head, rest)
    let fields ← groupList (withFollowingComma (parsePattern fuel)) fuel inside
    return (.tupleStruct head openParen (fields.map Prod.fst) (fields.filterMap Prod.snd) closeParen,
      rest)
termination_by structural fuel _ => fuel

private def angleList {α : Type} (parse : Cursor → Except Diagnostic (Parsed α)) (fuel : Nat) (c : Cursor) :
    Except Diagnostic (List α × Span × Cursor) := do
  let (_, rest) ← requirePunct '<' c
  let (items, rest) ← commaList (fun c => (punct '>' c).isSome) ", or >" parse fuel rest
  let (closeSpan, rest) ← requirePunct '>' rest
  return (items, closeSpan, rest)

private def pathKeyword : String → Option PathKeyword
  | "crate" => some .crate
  | "self" => some .self
  | "super" => some .super
  | "Self" => some .selfType
  | _ => none

private def pathName (c : Cursor) : Except Diagnostic (Parsed PathName) := do
  if let .leaf span (.word spelling) :: rest := c.trees then
    if let some keyword := pathKeyword spelling then
      return (.keyword span keyword, { c with trees := rest })
  if let some (dollar, rest) := punct '$' c then
    if let some (name, _) := word "crate" rest then
      throw (diagnostic .unsupported ⟨dollar.startByte, name.endByte⟩
        "$crate is outside this source profile")
  (identifier c).map fun (name, rest) => (.ident name, rest)

private def pathArgument (parse : Cursor → Except Diagnostic (Parsed Ty))
    (c : Cursor) : Except Diagnostic (Parsed (Ty × Option Span)) := do
  if (punct '\'' c).isSome then
    throw (diagnostic .unsupported c.span "lifetime path arguments are outside this profile")
  if (group .brace c).isSome || (punct '-' c).isSome ||
      (word "true" c).isSome || (word "false" c).isSome ||
      (match c.trees with
       | .leaf _ (.decimal _) :: _ | .leaf _ (.literal ..) :: _ => true
       | _ => false) then
    throw (diagnostic .unsupported c.span "const path arguments are outside this profile")
  withFollowingComma parse c

private def pathSegment (parse : Cursor → Except Diagnostic (Parsed Ty))
    (fuel : Nat) (context : PathContext) (c : Cursor) :
    Except Diagnostic (Parsed (PathSegment Ty PathName)) := do
  let (name, rest) ← pathName c
  let (turbofish, argsStart) := match colonColon rest with
    | some (span, after) => (some span, after)
    | none => (none, rest)
  if context == .ty && (group .paren argsStart).isSome then
    throw (diagnostic .unsupported argsStart.span
      "parenthesized type path arguments are outside this profile")
  if context == .ty || turbofish.isSome then
    if let some (openAngle, inside) := punct '<' argsStart then
      let (items, closing) ← commaList (fun c => (punct '>' c).isSome) ", or >"
        (pathArgument parse) fuel inside
      let (closeAngle, rest) ← requirePunct '>' closing
      return (⟨name, some ⟨turbofish, openAngle, items.map Prod.fst,
        items.filterMap Prod.snd, closeAngle⟩⟩, rest)
  return (⟨name, none⟩, rest)

private def pathSteps (parse : Cursor → Except Diagnostic (Parsed Ty)) (context : PathContext)
    (argFuel : Nat) : Nat → Cursor → Except Diagnostic (Parsed (List (PathStep Ty PathName)))
  | fuel, c => do
    let some (separator, after) := colonColon c | return ([], c)
    match fuel with
    | 0 => throw (exhausted c)
    | fuel + 1 =>
      let (segment, rest) ← pathSegment parse argFuel context after
      let (steps, rest) ← pathSteps parse context argFuel fuel rest
      return (⟨separator, segment⟩ :: steps, rest)

private def segmentEnd (segment : PathSegment Ty PathName) : Nat :=
  segment.arguments.elim segment.name.span.endByte (·.closeAngle.endByte)

private def parsePath (context : PathContext)
    (parse : Cursor → Except Diagnostic (Parsed Ty)) (fuel : Nat) (c : Cursor) :
    Except Diagnostic (Parsed (SourcePath Ty)) := do
  let (leading, c) := match colonColon c with
    | some (span, rest) => (some span, rest)
    | none => (none, c)
  if context == .expr && leading.isNone && (punct '$' c).isNone &&
      (match c.trees with | .leaf _ (.word _) :: _ => false | _ => true) then
    throw (expected c "expression")
  let (first, rest) ← pathSegment parse fuel context c
  let (steps, rest) ← pathSteps parse context fuel fuel rest
  let start := leading.elim first.name.span.startByte Span.startByte
  let last := steps.getLast?.elim first (·.segment)
  return (⟨⟨start, segmentEnd last⟩, leading, first, steps⟩, rest)

private def parseQualifiedPath (context : PathContext)
    (parse : Cursor → Except Diagnostic (Parsed Ty)) (fuel : Nat) (c : Cursor) :
    Except Diagnostic (Parsed (QualifiedPath Ty)) := do
  let (openAngle, rest) ← requirePunct '<' c
  let (selfTy, rest) ← parse rest
  let (asTrait, rest) ←
    if let some (asSpan, rest) := word "as" rest then do
      let (traitPath, rest) ← parsePath .ty parse fuel rest
      pure (some (asSpan, traitPath), rest)
    else pure (none, rest)
  let (closeAngle, rest) ← requirePunct '>' rest
  let (separator, rest) ← require (colonColon rest) rest "::"
  let (first, rest) ← pathSegment parse fuel context rest
  let (steps, rest) ← pathSteps parse context fuel fuel rest
  let last := steps.getLast?.elim first (·.segment)
  return (⟨⟨openAngle.startByte, segmentEnd last⟩, openAngle, selfTy, asTrait, closeAngle,
    ⟨separator, first⟩, steps⟩, rest)

private def identSegment (segment : PathSegment Ty PathName) : Option (PathSegment Ty) := do
  let .ident name := segment.name | none
  return ⟨name, segment.arguments⟩

private def pathAs {α : Type} (single : Span → Ident → List Ty → α)
    (multiple : Span → MultiSegmentPath Ty → α) (source : SourcePath Ty → α)
    (path : SourcePath Ty) : α := Id.run do
  if path.leadingColonColon.isSome then return source path
  let some first := identSegment path.first | return source path
  let some steps := path.rest.mapM (fun step =>
      (identSegment step.segment).map (⟨step.separator, ·⟩ : PathSegment Ty → PathStep Ty))
    | return source path
  match steps with
  | [] => return single path.span first.name (first.arguments.elim [] (·.args))
  | second :: rest => return multiple path.span ⟨first, second, rest⟩

private def parseTy : Nat → Cursor → Except Diagnostic (Parsed Ty)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if let some (amp, rest) := punct '&' c then
      let (lt, rest) ←
        if (punct '\'' rest).isSome then
          (lifetime rest).map fun (lt, rest) => (some lt, rest)
        else pure (none, rest)
      let (mutability, rest) := mutability rest
      let (pointee, rest) ← parseTy fuel rest
      return (.ref ⟨amp.startByte, pointee.span.endByte⟩ lt mutability pointee, rest)
    if let some (openParen, closeParen, inside, rest) := groupTokens .paren c then
      let span : Span := ⟨openParen.startByte, closeParen.endByte⟩
      if inside.trees.isEmpty then return (.unit span, rest)
      let items ← groupList (withFollowingComma (parseTy fuel)) fuel inside
      if let [(inner, none)] := items then
        return (.paren span openParen inner closeParen, rest)
      return (.tuple span openParen (items.map Prod.fst) (items.filterMap Prod.snd) closeParen, rest)
    if let some (openBracket, closeBracket, inside, rest) := groupTokens .bracket c then
      let span : Span := ⟨openBracket.startByte, closeBracket.endByte⟩
      let (element, inside) ← parseTy fuel inside
      if inside.trees.isEmpty then return (.slice span openBracket element closeBracket, rest)
      let (semi, lengthStart) ← requirePunct ';' inside
      let .leaf lengthSpan (.decimal length) :: afterLength := lengthStart.trees
        | throw (expected lengthStart "unsuffixed decimal array length")
      finish { lengthStart with trees := afterLength }
      return (.array span openBracket element semi lengthSpan length closeBracket, rest)
    if let some (star, afterStar) := punct '*' c then
      let (qualifier, mutability, afterQualifier) ←
        if let some (qualifier, afterQualifier) := word "const" afterStar then
          pure (qualifier, .immutable, afterQualifier)
        else if let some (qualifier, afterQualifier) := word "mut" afterStar then
          pure (qualifier, .mutable, afterQualifier)
        else throw (expected afterStar "const or mut after *")
      let (pointee, rest) ← parseTy fuel afterQualifier
      return (.rawPtr ⟨star.startByte, pointee.span.endByte⟩ star qualifier mutability pointee, rest)
    if (punct '<' c).isSome then
      let (path, rest) ← parseQualifiedPath .ty (parseTy fuel) fuel c
      return (.qualifiedPath path, rest)
    let (path, rest) ← parsePath .ty (parseTy fuel) fuel c
    return (pathAs Ty.path Ty.multiPath Ty.sourcePath path, rest)
termination_by structural fuel _ => fuel

/-- Each descent through the grammar consumes input or enters a physical group
within a bounded number of calls. For source-produced trees, the total number
of trees is bounded by the original byte length. -/
private def budget (eofByte : Nat) : Nat :=
  8 * eofByte + 16

/-- Use the existing identifier grammar at the front of a sibling list. -/
public def identPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Ident × List TokenTree) := do
  let (name, rest) ← identifier ⟨trees, eofByte⟩
  return (name, rest.trees)

/-- Use the existing type grammar with the source-sized budget. -/
public def typePrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Ty × List TokenTree) := do
  let (ty, rest) ← parseTy (budget eofByte) ⟨trees, eofByte⟩
  return (ty, rest.trees)

/-- Shared delegates for file and local extern blocks. -/
public abbrev externMemberParsers : ForeignMemberParsers := ⟨identPrefix, typePrefix⟩

private def localExternAttrs (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Attribute × List TokenTree) :=
  match trees with
  | .leaf _ (.punct '#' _) :: _ => ItemSequence.parseOuterAttrs eofByte trees
  | _ => .ok ([], trees)

/-- Try the extern item statement at the front of a block. The enclosing
block spends one step and resumes at the exact returned suffix. -/
public def localExternStmtPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option (Stmt × List TokenTree)) :=
  match fuel with
  | 0 => .error (exhausted ⟨trees, eofByte⟩)
  | _ + 1 =>
    match localExternAttrs eofByte trees with
    -- Leave non-extern input and its diagnostics to the ordinary block grammar.
    | .error _ => .ok none
    | .ok (attrs, input) =>
      match input with
      | .leaf _ (.word "unsafe") :: .leaf _ (.word "extern") :: _ => do
        let (block, rest) ← parseExternBlockPrefixWith externMemberParsers eofByte input
        return some (.externBlock attrs block, rest)
      | _ => .ok none

private abbrev Operand := { expr : Expr // IsNonAssignment expr }
private abbrev ParsedExpr := { expr : Expr // RightAssociated expr }

private inductive ExprContext where
  | expr
  | statement
  | loopHead
  deriving BEq

private def ExprContext.operand : ExprContext → ExprContext
  | .statement => .expr
  | context => context

private def breakEnd (context : ExprContext) (c : Cursor) : Bool :=
  c.trees.isEmpty || (punct ';' c).isSome || (punct ',' c).isSome ||
    (context == .loopHead && (group .brace c).isSome)

private def isLoopExpr : Expr → Bool
  | .loopExpr .. | .whileExpr .. | .whileLet .. | .forExpr .. | .forPattern .. => true
  | _ => false

private def bracedBlock (parseContents : Cursor → Except Diagnostic (List Stmt × Option Expr))
    (what : String) (c : Cursor) : Except Diagnostic (Parsed (Span × Span × Block)) := do
  let (openBrace, closeBrace, inside, rest) ← require (groupTokens .brace c) c what
  let (stmts, tail) ← parseContents inside
  return ((openBrace, closeBrace, .mk ⟨openBrace.startByte, closeBrace.endByte⟩ stmts tail), rest)

private def forPatternHead (fuel : Nat) (c : Cursor) : Except Diagnostic (Parsed (Pattern × Span)) := do
  let (pattern, rest) ← parsePattern fuel c
  let (inSpan, rest) ← require (word "in" rest) rest "in after for pattern"
  return ((pattern, inSpan), rest)

private def localLetBinder : Pattern → Option Binder
  | .ident name => some ⟨name.span, name, .immutable⟩
  | pat@(.mutIdent _ name) => some ⟨pat.span, name, .mutable⟩
  | _ => none

private def localLetAnnotation (fuel : Nat) (named : Option Binder) (c : Cursor) :
    Except Diagnostic (Parsed (Option Ty)) := do
  if let some (colonSpan, rest) := colon c then
    if named.isNone then
      throw (diagnostic .unsupported colonSpan "type annotations require a named let binding")
    (parseTy fuel rest).map fun (ty, rest) => (some ty, rest)
  else
    pure (none, c)

private def initializedLet (parseInit : Cursor → Except Diagnostic (Parsed ParsedExpr))
    (fuel : Nat) (start : Span) (c : Cursor) : Except Diagnostic (Parsed Stmt) := do
  let (pattern, rest) ← parsePattern fuel c
  let named := localLetBinder pattern
  let (annotation, rest) ← localLetAnnotation fuel named rest
  let (equalsSpan, rest) ← require (equals rest) rest "="
  let (init, rest) ← parseInit rest
  let (semi, rest) ← requirePunct ';' rest
  let span : Span := ⟨start.startByte, semi.endByte⟩
  let stmt := match named with
    | some binder => Stmt.letBind span binder annotation init.val
    | none => Stmt.letPattern span start pattern equalsSpan init.val semi
  return (stmt, rest)

-- Both expression selections use the existing assignment token and recurse on its right.
@[simp] private def finishAssignment {α β : Type} (parseRight : Cursor → Except Diagnostic (Parsed β))
    (asOperand : α → β) (assign : α → β → β) (lhs : α) (c : Cursor) :
    Except Diagnostic (Parsed β) := do
  if let some (_, afterEquals) := equals c then
    let (rhs, rest) ← parseRight afterEquals
    return (assign lhs rhs, rest)
  return (asOperand lhs, c)

private def numericLiteralKind : LiteralKind → Option NumericLiteralKind
  | .binary => some .binary
  | .octal => some .octal
  | .hexadecimal => some .hexadecimal
  | .decimalFloat none => some .decimalFloat
  | _ => none

mutual

private def parseExpr : Nat → ExprContext → Cursor → Except Diagnostic (Parsed ParsedExpr)
  | 0, _, c => .error (exhausted c)
  | fuel + 1, context, c => do
    let statementHead := context == .statement
    -- A bare block at statement position ends there unless followed by a method suffix.
    if statementHead && ((group .brace c).any fun (_, _, rest) => (methodDot rest).isNone) then
      let (block, rest) ← parseBlock fuel c
      return (⟨.block block, .operand trivial⟩, rest)
    let (lhs, rest) ← parsePrefix fuel context c
    if statementHead && isLoopExpr lhs.val then
      return (⟨lhs.val, .operand lhs.property⟩, rest)
    finishAssignment (parseExpr fuel context.operand) (fun lhs => ⟨lhs.val, .operand lhs.property⟩)
      (fun lhs rhs =>
        ⟨.assign ⟨lhs.val.span.startByte, rhs.val.span.endByte⟩ lhs.val rhs.val,
          .assign lhs.property rhs.property⟩) lhs rest
termination_by structural fuel _ _ => fuel

private def parsePrefix : Nat → ExprContext → Cursor → Except Diagnostic (Parsed Operand)
  | 0, _, c => .error (exhausted c)
  | fuel + 1, context, c => do
    if let some (amp, rest) := punct '&' c then
      if let some (raw, qualifier, mutability, rest) := rawBorrowModifiers rest then
        let (operand, rest) ← parsePrefix fuel context.operand rest
        let span := ⟨amp.startByte, operand.val.span.endByte⟩
        return (⟨.rawBorrow span amp raw qualifier mutability operand.val, trivial⟩, rest)
      let (mutability, rest) := mutability rest
      let (operand, rest) ← parsePrefix fuel context.operand rest
      return (⟨.borrow ⟨amp.startByte, operand.val.span.endByte⟩ mutability operand.val,
        trivial⟩, rest)
    if let some (star, rest) := punct '*' c then
      let (operand, rest) ← parsePrefix fuel context.operand rest
      return (⟨.deref ⟨star.startByte, operand.val.span.endByte⟩ operand.val, trivial⟩, rest)
    let (atom, rest) ← parseAtom fuel context c
    -- Like a bare block, a loop at statement position only continues with a method suffix.
    if context == .statement && isLoopExpr atom.val && (methodDot rest).isNone then
      return (atom, rest)
    parsePostfix fuel atom rest
termination_by structural fuel _ _ => fuel

private def parsePostfix : Nat → Operand → Cursor → Except Diagnostic (Parsed Operand)
  | 0, _, c => .error (exhausted c)
  | fuel + 1, receiver, c => do
    let parseArgs := groupList (fun c => (parseExpr fuel .expr c).map
      fun (arg, rest) => (arg.val, rest)) fuel
    let startByte := receiver.val.span.startByte
    if let some (span, inside, rest) := group .paren c then
      let args ← parseArgs inside
      let call := Expr.call ⟨startByte, span.endByte⟩ receiver.val args
      return ← parsePostfix fuel ⟨call, trivial⟩ rest
    let some (dotSpan, rest) := methodDot c | return (receiver, c)
    let (method, rest) ← identifier rest
    let (typeArgs, rest) ←
      if let some (colons, rest) := colonColon rest then do
        let (types, close, rest) ← angleList (parseTy fuel) fuel rest
        pure (some (Span.mk colons.startByte close.endByte, types), rest)
      else pure (none, rest)
    let (span, inside, rest) ← require (group .paren rest) rest "method argument group"
    let args ← parseArgs inside
    let call := Expr.methodCall ⟨startByte, span.endByte⟩ receiver.val dotSpan method typeArgs span args
    parsePostfix fuel ⟨call, trivial⟩ rest
termination_by structural fuel _ _ => fuel

private def parseAtom : Nat → ExprContext → Cursor → Except Diagnostic (Parsed Operand)
  | 0, _, c => .error (exhausted c)
  | fuel + 1, context, c => do
    let (writtenLabel, start) ← loopLabel c
    let loopSpan := fun closeBrace : Span => Span.mk c.span.startByte closeBrace.endByte
    if let some (keyword, afterKeyword) := word "loop" start then
      let ((openBrace, closeBrace, body), rest) ←
        bracedBlock (parseBlockContents fuel) "brace group after loop" afterKeyword
      return (⟨.loopExpr (loopSpan closeBrace) writtenLabel keyword openBrace closeBrace body,
        trivial⟩, rest)
    if let some (keyword, afterKeyword) := word "while" start then
      if let some (letSpan, rest) := word "let" afterKeyword then
        let (pattern, rest) ← parsePattern fuel rest
        let (equalsSpan, rest) ← require (equals rest) rest "= after while let pattern"
        -- In this profile only assignment has lower precedence than the scrutinee.
        let (scrutinee, rest) ← parsePrefix fuel .loopHead rest
        let ((openBrace, closeBrace, body), rest) ←
          bracedBlock (parseBlockContents fuel) "brace group after while let scrutinee" rest
        return (⟨.whileLet (loopSpan closeBrace) writtenLabel keyword letSpan pattern
          equalsSpan scrutinee.val openBrace closeBrace body, trivial⟩, rest)
      let (condition, rest) ← parseExpr fuel .loopHead afterKeyword
      let ((openBrace, closeBrace, body), rest) ←
        bracedBlock (parseBlockContents fuel) "brace group after while condition" rest
      return (⟨.whileExpr (loopSpan closeBrace) writtenLabel keyword condition.val
        openBrace closeBrace body, trivial⟩, rest)
    if let some (keyword, afterKeyword) := word "for" start then
      let ((pattern, inSpan), rest) ← forPatternHead fuel afterKeyword
      let (iterator, rest) ← parseExpr fuel .loopHead rest
      let ((openBrace, closeBrace, body), rest) ←
        bracedBlock (parseBlockContents fuel) "brace group after for iterator" rest
      let span := loopSpan closeBrace
      match pattern with
      | .ident name =>
        return (⟨.forExpr span writtenLabel keyword name inSpan iterator.val openBrace closeBrace body,
          trivial⟩, rest)
      | pattern =>
        return (⟨.forPattern span writtenLabel keyword pattern inSpan iterator.val openBrace closeBrace body,
          trivial⟩, rest)
    if writtenLabel.isSome then throw (expected start "loop, while or for after label")
    if let some (keyword, rest) := word "break" c then
      let (target, rest) ← optionalLabel rest
      let (value, rest) ←
        if breakEnd context rest then pure (none, rest)
        else do
          let (value, rest) ← parseExpr fuel context.operand rest
          unless breakEnd context rest do throw (expected rest "end of break value")
          pure (some value.val, rest)
      let endByte := value.elim (target.elim keyword.endByte (·.span.endByte)) (·.span.endByte)
      let span : Span := ⟨keyword.startByte, endByte⟩
      match target with
      | some target => return (⟨.breakExpr span keyword target value, trivial⟩, rest)
      | none => return (⟨.unlabeledBreak span keyword value, trivial⟩, rest)
    if let some (keyword, rest) := word "continue" c then
      let (target, rest) ← optionalLabel rest
      match target with
      | some target =>
        return (⟨.continueExpr ⟨keyword.startByte, target.span.endByte⟩ keyword target, trivial⟩, rest)
      | none => return (⟨.unlabeledContinue keyword, trivial⟩, rest)
    if let some (span, inside, rest) := group .paren c then
      if inside.trees.isEmpty then return (⟨.unit span, trivial⟩, rest)
      let (inner, remainder) ← parseExpr fuel .expr inside
      finish remainder
      return (⟨.paren span inner.val, trivial⟩, rest)
    if (group .brace c).isSome then
      let (block, rest) ← parseBlock fuel c
      return (⟨.block block, trivial⟩, rest)
    if let .leaf span (.decimal digits) :: rest := c.trees then
      return (⟨.natLit span digits, trivial⟩, { c with trees := rest })
    if let .leaf span (.literal kind spelling) :: rest := c.trees then
      if let some numericKind := numericLiteralKind kind then
        return (⟨.numericLit span numericKind spelling, trivial⟩, { c with trees := rest })
    if (punct '<' c).isSome then
      let (path, rest) ← parseQualifiedPath .expr (parseTy fuel) fuel c
      return (⟨.qualifiedPath path, trivial⟩, rest)
    let (path, rest) ← parsePath .expr (parseTy fuel) fuel c
    return (pathAs (fun span name args => ⟨.path span name args, trivial⟩)
      (fun span path => ⟨.multiPath span path, trivial⟩)
      (fun path => ⟨.sourcePath path, trivial⟩) path, rest)
termination_by structural fuel _ _ => fuel

private def parseBlock : Nat → Cursor → Except Diagnostic (Parsed Block)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    let ((_, _, body), rest) ← bracedBlock (parseBlockContents fuel) "brace group" c
    return (body, rest)
termination_by structural fuel _ => fuel

private def parseBlockContents : Nat → Cursor → Except Diagnostic (List Stmt × Option Expr)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if c.trees.isEmpty then return ([], none)
    if let some (semi, rest) := punct ';' c then
      let (stmts, tail) ← parseBlockContents fuel rest
      return (.empty semi :: stmts, tail)
    if let some (start, rest) := word "let" c then
      let (stmt, rest) ← initializedLet (parseExpr fuel .expr) fuel start rest
      let (stmts, tail) ← parseBlockContents fuel rest
      return (stmt :: stmts, tail)
    if let some (stmt, rest) ← localExternStmtPrefix (fuel + 1) c.eofByte c.trees then
      let (stmts, tail) ← parseBlockContents fuel { c with trees := rest }
      return (stmt :: stmts, tail)
    let (expr, rest) ← parseExpr fuel .statement c
    if rest.trees.isEmpty then return ([], some expr.val)
    let (semi, rest) ← require (punct ';' rest) rest "; or end of block"
    let (stmts, tail) ← parseBlockContents fuel rest
    return (.exprSemi ⟨expr.val.span.startByte, semi.endByte⟩ expr.val :: stmts, tail)
termination_by structural fuel _ => fuel

end

/-- Parse the ordinary brace-delimited block with a caller-supplied budget,
leaving the block's siblings untouched. -/
public def blockPrefixWithFuel (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Block × List TokenTree) := do
  let (block, rest) ← parseBlock fuel ⟨trees, eofByte⟩
  return (block, rest.trees)

/-- One step of the ordinary block grammar for additive block entries. The
argument is the budget *after* spending the current contents step. `inl`
terminates at EOF with the optional expression tail; `inr` owns one statement
and returns its original remaining siblings. No selected syntax is used here. -/
public def legacyBlockEntryPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Sum (Option Expr) (Stmt × List TokenTree)) := do
  let c : Cursor := ⟨trees, eofByte⟩
  if c.trees.isEmpty then return .inl none
  if let some (semi, rest) := punct ';' c then
    return .inr (.empty semi, rest.trees)
  if let some (start, rest) := word "let" c then
    let (stmt, rest) ← initializedLet (parseExpr fuel .expr) fuel start rest
    return .inr (stmt, rest.trees)
  if let some entry ← localExternStmtPrefix (fuel + 1) eofByte trees then
    return .inr entry
  let (expr, rest) ← parseExpr fuel .statement c
  if rest.trees.isEmpty then return .inl (some expr.val)
  let (semi, rest) ← require (punct ';' rest) rest "; or end of block"
  return .inr (.exprSemi ⟨expr.val.span.startByte, semi.endByte⟩ expr.val, rest.trees)

private def parseParam (fuel : Nat) (c : Cursor) : Except Diagnostic (Parsed Param) := do
  let (binder, rest) ← binder c
  let (_, rest) ← require (colon rest) rest ":"
  let (ty, rest) ← parseTy fuel rest
  return (⟨⟨binder.span.startByte, ty.span.endByte⟩, binder, ty⟩, rest)

private def distinctNames (names : List Ident) : Except Diagnostic Unit := do
  let mut seen := []
  for name in names do
    if seen.contains name.text then
      throw (diagnostic .expected name.span "duplicate parameter name")
    seen := name.text :: seen

/-- The optional type-parameter clause used immediately after a function name. -/
public def fnTypeParams (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Ident × List TokenTree) := do
  let c : Cursor := ⟨trees, eofByte⟩
  let (typeParams, rest) ←
    if (punct '<' c).isSome then
      (angleList identifier fuel c).map fun (params, _, rest) => (params, rest)
    else pure ([], c)
  distinctNames typeParams
  return (typeParams, rest.trees)

private def parseFnHeader (fuel : Nat) (allowTypeParams : Bool) (c : Cursor) :
    Except Diagnostic (Parsed (AssociatedFnHeader × List Ident)) := do
  let (start, rest) ← require (word "fn" c) c "fn"
  let (name, rest) ← identifier rest
  let (typeParams, trees) ←
    if allowTypeParams then fnTypeParams fuel rest.eofByte rest.trees
    else pure ([], rest.trees)
  let rest := { rest with trees }
  let (openParen, closeParen, inside, rest) ← require (groupTokens .paren rest) rest "parameter group"
  let params ← groupList (parseParam fuel) fuel inside
  distinctNames (params.map (·.binder.name))
  let (returnType, rest) ←
    if (punct '-' rest).isSome then do
      let (arrowSpan, afterArrow) ← require (jointPair '-' '>' rest) rest "->"
      (parseTy fuel afterArrow).map fun (ty, rest) => (some (arrowSpan, ty), rest)
    else pure (none, rest)
  return ((⟨start, name, openParen, closeParen, params, returnType⟩, typeParams), rest)

private def parseFunction (fuel : Nat) (c : Cursor) : Except Diagnostic (Parsed FnItem) := do
  let ((header, typeParams), rest) ← parseFnHeader fuel true c
  let (body, rest) ← parseBlock fuel rest
  return (⟨⟨header.keywordSpan.startByte, body.span.endByte⟩, header.name, typeParams,
    header.params, header.returnType.map Prod.snd, body⟩, rest)

private def parseItems : Nat → Cursor → Except Diagnostic (List FnItem)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if c.trees.isEmpty then return []
    let (item, rest) ← parseFunction fuel c
    if (word "fn" rest).isNone then
      finish rest
      return [item]
    let items ← parseItems fuel rest
    return (item :: items)

/-- Parse one function from the front of a tree list with the source-sized budget. -/
public def functionPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (FnItem × List TokenTree) := do
  let (item, rest) ← parseFunction (budget eofByte) ⟨trees, eofByte⟩
  return (item, rest.trees)

/-- Parse one nongeneric associated function after decoration. Only a trait
declaration may pass `allowDeclaration := true` to admit a semicolon body. -/
public def associatedFunctionPrefix (eofByte : Nat) (allowDeclaration : Bool)
    (trees : List TokenTree) : Except Diagnostic (AssociatedFn × List TokenTree) := do
  let fuel := budget eofByte
  let ((header, _), rest) ← parseFnHeader fuel false ⟨trees, eofByte⟩
  let start := header.keywordSpan.startByte
  match rest.trees with
  | .group .brace openBrace closeBrace _ :: _ =>
    let (block, rest) ← parseBlock fuel rest
    return (⟨⟨start, closeBrace.endByte⟩, header, .definition openBrace closeBrace block⟩, rest.trees)
  | .leaf semiSpan (.punct ';' _) :: suffix =>
    if allowDeclaration then
      return (⟨⟨start, semiSpan.endByte⟩, header, .declaration semiSpan⟩, suffix)
    throw (expected rest "brace group")
  | _ => throw (expected rest (if allowDeclaration then "brace group or ;" else "brace group"))

/-- Parse one pattern with the remaining fuel of the enclosing production. -/
public def patternPrefixWithFuel (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Pattern × List TokenTree) := do
  let (pattern, rest) ← parsePattern fuel ⟨trees, eofByte⟩
  return (pattern, rest.trees)

/-- Parse one pattern from the shared source fragment, leaving the original siblings.
Each tuple-struct field group must contain a complete comma-separated pattern
list. Use the source EOF byte or the enclosing closing delimiter's start byte. -/
public def patternPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Pattern × List TokenTree) :=
  patternPrefixWithFuel (budget eofByte) eofByte trees

/-- The pattern and `in` portion of the production `for` header. Starts after
the `for` keyword and leaves the iterator and body siblings available. -/
public def forPatternHeadPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic ((Pattern × Span) × List TokenTree) := do
  let (header, rest) ← forPatternHead fuel ⟨trees, eofByte⟩
  return (header, rest.trees)

/-- The type delegate of an initialized local let, with the block's fuel.
The returned offset is the one passed to the following initializer. -/
public def localLetTypePrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Ty × List TokenTree × Nat) := do
  let (ty, rest) ← parseTy fuel ⟨trees, eofByte⟩
  return (ty, rest.trees, rest.eofByte)

/-- The existing atom step in expression context, at the exact child fuel.
Keep atom internals outside the operational precedence relation. -/
public def precedenceAtomPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Expr × List TokenTree × Nat) := do
  let (atom, rest) ← parseAtom fuel .expr ⟨trees, eofByte⟩
  return (atom.val, rest.trees, rest.eofByte)

/-- The existing postfix call argument list with its original child EOF. -/
public def precedenceCallArguments (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Expr) :=
  groupList (fun c => (parseExpr fuel .expr c).map fun (arg, rest) => (arg.val, rest))
    fuel ⟨trees, eofByte⟩

/-- The initializer delegate of an initialized local let, with the block's fuel. -/
public def localLetInitPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Expr × List TokenTree) := do
  let (init, rest) ← parseExpr fuel .expr ⟨trees, eofByte⟩
  return (init.val, rest.trees)

/-- Parse one initialized local let with the fuel available to the statement
inside a block, consuming its keyword and semicolon and preserving its suffix. -/
public def initializedLetPrefix (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Stmt × List TokenTree) := do
  let c : Cursor := ⟨trees, eofByte⟩
  let (start, afterLet) ← require (word "let" c) c "let"
  let (stmt, rest) ← initializedLet (parseExpr fuel .expr) fuel start afterLet
  return (stmt, rest.trees)

/-- Use the shared unqualified path production at the front of grouped siblings. -/
public def pathPrefix (context : PathContext) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (SourcePath Ty × List TokenTree) := do
  let fuel := budget eofByte
  let (path, rest) ← parsePath context (parseTy fuel) fuel ⟨trees, eofByte⟩
  return (path, rest.trees)

/-- Use the shared qualified path production at the front of grouped siblings. -/
public def qualifiedPathPrefix (context : PathContext) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (QualifiedPath Ty × List TokenTree) := do
  let fuel := budget eofByte
  let (path, rest) ← parseQualifiedPath context (parseTy fuel) fuel ⟨trees, eofByte⟩
  return (path, rest.trees)

private def atRangeDot (trees : List TokenTree) : Bool :=
  (parseCompoundPunctuationPrefix trees).any fun (written, _) =>
    match written.kind with
    | .dotDot | .dotDotEq | .dotDotDot => true
    | _ => false

-- Only the selected tight head can enter a marked parenthesis group. Look
-- through parenthesis trees for the marker, leaving other groups opaque here.
private def hasParenRangeDot : List TokenTree → Bool
  | [] => false
  | .group .paren _ _ children :: rest => hasParenRangeDot children || hasParenRangeDot rest
  | tree :: rest => atRangeDot (tree :: rest) || hasParenRangeDot rest
termination_by trees => sizeOf trees
decreasing_by all_goals simp_wf; omega

private def markedCall : List TokenTree → Option (Span × Span × List TokenTree × List TokenTree)
  | .leaf _ (.word _) :: .group .paren opening closing children :: rest =>
    if hasParenRangeDot children then some (opening, closing, children, rest) else none
  | _ => none

-- Select only the bounded explicit-trait form. The existing qualified path
-- parser below checks the words and constructs the written path.
private def markedQualifiedCall : List TokenTree → Bool
  | .leaf _ (.punct '<' _) :: .leaf _ (.word _) :: .leaf _ (.word "as") ::
    .leaf _ (.word _) :: .leaf _ (.punct '>' _) :: .leaf _ (.punct ':' .joint) ::
    .leaf _ (.punct ':' _) :: .leaf _ (.word _) :: .group .paren _ _ children :: _ =>
      hasParenRangeDot children
  | _ => false

private def hasNamedQualification (callee : QualifiedPath Ty) : Bool :=
  match callee.selfTy, callee.asTrait, callee.first.segment.name with
  | .path .., some (_, traitPath), .ident _ =>
    match traitPath.first.name with
    | .ident _ => true
    | _ => false
  | _, _, _ => false

-- A marked parenthesis receiver can enter the plain method chain. Each
-- complete envelope consumes one chain step. Argument parsing keeps its
-- original budget, and an unsupported suffix stops even at zero chain fuel.
private def selectedParenMethods (parseChild : Cursor → Except Diagnostic (Parsed RangeEnabledExpr))
    (argFuel : Nat) : Nat → SelectedRangeGroup → Cursor → Except Diagnostic (Parsed SelectedRangeGroup)
  | chainFuel, receiver, c => do
    match c.trees with
    | .leaf dot (.punct '.' spacing) :: name@(.leaf _ (.word _)) ::
        arguments@(.group .paren opening closing children) :: rest =>
      match chainFuel with
      | 0 => throw (exhausted c)
      | fuel + 1 =>
        let (method, _) ← identifier { c with trees := name :: arguments :: rest }
        let args ← groupList (withFollowingComma parseChild) argFuel ⟨children, closing.startByte⟩
        let call := SelectedRangeGroup.methodCall receiver dot spacing method opening closing
          (args.map Prod.fst) (args.filterMap Prod.snd)
        selectedParenMethods parseChild argFuel fuel call { c with trees := rest }
    | _ => return (receiver, c)
termination_by structural chainFuel _ _ => chainFuel

private def selectedTight (parseChild : Cursor → Except Diagnostic (Parsed RangeEnabledExpr))
    (fuel : Nat) (c : Cursor) : Except Diagnostic (Parsed SelectedRangeOperand) := do
  if let some (opening, closing, children, rest) := markedCall c.trees then
    let (callee, _) ← identifier c
    let args ← groupList (withFollowingComma parseChild) fuel ⟨children, closing.startByte⟩
    return (.inr (.call callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd)),
      { c with trees := rest })
  if markedQualifiedCall c.trees then
    let (callee, afterCallee) ← parseQualifiedPath .expr (parseTy fuel) fuel c
    unless hasNamedQualification callee do
      throw (diagnostic .unsupported callee.span "selected trait-qualified calls require identifier names")
    let (opening, closing, inside, rest) ←
      require (groupTokens .paren afterCallee) afterCallee "qualified call argument group"
    let args ← groupList (withFollowingComma parseChild) fuel inside
    return (.inr (.qualifiedCall callee opening closing (args.map Prod.fst) (args.filterMap Prod.snd)), rest)
  if let some (opening, closing, inside, rest) := groupTokens .paren c then
    if hasParenRangeDot inside.trees then
      let (expr, childRest) ← parseChild inside
      finish childRest
      let (receiver, rest) ← selectedParenMethods parseChild fuel fuel (.paren opening closing expr) rest
      return (.inr receiver, rest)
  let (operand, rest) ← parsePrefix fuel .expr c
  return (.inl operand.val, rest)

private def rejectRangeContinuation (c : Cursor) : Except Diagnostic Unit := do
  if atRangeDot c.trees then
    -- This retains the whole ellipsis diagnostic even in a second operator position.
    let (operator, _) ← parseRangeOperatorPrefix c.eofByte c.trees
    throw (diagnostic .unsupported operator.span "chained range expressions are outside this expression profile")

private def rangeSlot (parseTight : Cursor → Except Diagnostic (Parsed SelectedRangeOperand))
    (start : Option SelectedRangeOperand) (c : Cursor) : Except Diagnostic (Parsed RangeEnabledExpr) := do
  let (operator, siblings) ← parseRangeOperatorPrefix c.eofByte c.trees
  let endInput := { c with trees := siblings }
  if rangeBoundary siblings then
    if operator.kind == .inclusive then throw (expected endInput "an inclusive range end")
    return (.fromRange start operator none, endInput)
  rejectRangeContinuation endInput
  let (stop, rest) ← parseTight endInput
  unless rangeBoundary rest.trees do
    rejectRangeContinuation rest
    throw (expected rest "end of range expression")
  return (.fromRange start operator (some stop), rest)

private def parseRangeEnabled : Nat → Cursor → Except Diagnostic (Parsed RangeEnabledExpr)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    let parseTight := selectedTight (parseRangeEnabled fuel) fuel
    if atRangeDot c.trees then
      return ← rangeSlot parseTight none c
    let (lhs, rest) ← parseTight c
    if atRangeDot rest.trees then
      return ← rangeSlot parseTight (some lhs) rest
    match lhs with
    | .inl operand =>
      finishAssignment (parseRangeEnabled fuel) RangeEnabledExpr.operand
        (fun lhs rhs => .assign ⟨lhs.span.startByte, rhs.span.endByte⟩ lhs rhs) operand rest
    | .inr grouped =>
      if let some (span, _) := equals rest then
        throw (diagnostic .unsupported span "selected range group cannot be an assignment target")
      return (.group grouped, rest)
termination_by structural fuel _ => fuel

/-- Choose the production expression prefix. The range selection enters
marked parentheses and marked argument lists of bare and scoped qualified calls. -/
public def expressionPrefix (selection : ExprSelection) (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (selection.Result × List TokenTree) :=
  match selection with
  | .legacy => localLetInitPrefix fuel eofByte trees
  | .ranges => do
    let (expr, rest) ← parseRangeEnabled fuel ⟨trees, eofByte⟩
    return (expr, rest.trees)

/-- Legacy selection is the existing initializer prefix, including errors and suffixes. -/
public theorem expressionPrefix_legacy (fuel eofByte : Nat) (trees : List TokenTree) :
    expressionPrefix .legacy fuel eofByte trees = localLetInitPrefix fuel eofByte trees := by
  rw [expressionPrefix]

/-- Implementation of the complete-file entry point. -/
public def file (eofByte : Nat) (trees : List TokenTree) : Except Diagnostic File := do
  let items ← parseItems (budget eofByte) ⟨trees, eofByte⟩
  return ⟨⟨0, eofByte⟩, items⟩

/-- Implementation of the complete-expression entry point, with its assignment witness. -/
public def expression (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic { expr : Expr // RightAssociated expr } := do
  let (expr, rest) ← parseExpr (budget eofByte) .expr ⟨trees, eofByte⟩
  finish rest
  return expr

/-- Choose the production grammar for a complete expression. -/
public def expressionWith (selection : ExprSelection) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic selection.Result :=
  match selection with
  | .legacy => (expression eofByte trees).map Subtype.val
  | .ranges => do
    let (expr, rest) ← parseRangeEnabled (budget eofByte) ⟨trees, eofByte⟩
    finish rest
    return expr

end Silmaril.Languages.Rust.Grammar.Parser
