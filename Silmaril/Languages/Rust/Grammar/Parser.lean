module

public import Silmaril.Languages.Rust.Grammar.Rules
public import Silmaril.Languages.Rust.Token.Defs
public import Silmaril.Languages.Rust.Syntax.AssociatedFunction.Defs

/-! # Recursive descent over grouped Rust tokens -/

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

private def require {α : Type} (value : Option α) (c : Cursor) (what : String) :
    Except Diagnostic α :=
  match value with
  | some value => .ok value
  | none => .error (expected c what)

private def requirePunct (ch : Char) (c : Cursor) : Except Diagnostic (Parsed Span) :=
  require (punct ch c) c (toString ch)

private def colon (c : Cursor) : Option (Span × Cursor) :=
  if (jointPair ':' ':' c).isSome then none else punct ':' c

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

private def lifetime (c : Cursor) : Except Diagnostic (Parsed Lifetime) :=
  match c.trees with
  | .leaf openSpan (.punct '\'' .joint) :: .leaf nameSpan (.word text) :: rest =>
    if !text.isEmpty && (rawIdentText text).isNone &&
        (text == "static" || !isRust2024Reserved text) then
      .ok (⟨⟨openSpan.startByte, nameSpan.endByte⟩, text⟩, { c with trees := rest })
    else .error (expected c "reference lifetime")
  | _ => .error (expected c "reference lifetime")

private def mutability (c : Cursor) : Mutability × Cursor :=
  match word "mut" c with
  | some (_, rest) => (.mutable, rest)
  | none => (.immutable, c)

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

private def groupList {α : Type} (parse : Cursor → Except Diagnostic (Parsed α))
    (fuel : Nat) (c : Cursor) : Except Diagnostic (List α) :=
  (commaList (·.trees.isEmpty) "," parse fuel c).map Prod.fst

private def angleList {α : Type} (parse : Cursor → Except Diagnostic (Parsed α)) (fuel : Nat) (c : Cursor) :
    Except Diagnostic (List α × Span × Cursor) := do
  let (_, rest) ← requirePunct '<' c
  let (items, rest) ← commaList (fun c => (punct '>' c).isSome) ", or >" parse fuel rest
  let (closeSpan, rest) ← requirePunct '>' rest
  return (items, closeSpan, rest)

private def pathName (c : Cursor) : Except Diagnostic (Parsed Ident) := do
  if let .leaf span (.word spelling) :: _ := c.trees then
    if ["crate", "self", "super", "Self"].contains spelling then
      throw (diagnostic .unsupported span "keyword path segments are outside this profile")
  if let some (dollar, rest) := punct '$' c then
    if let some (name, _) := word "crate" rest then
      throw (diagnostic .unsupported ⟨dollar.startByte, name.endByte⟩
        "keyword path segments are outside this profile")
  identifier c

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
  let (ty, rest) ← parse c
  -- The comma-list parser consumes the separator after this lookahead records its span.
  return ((ty, (punct ',' rest).map Prod.fst), rest)

private def pathSegment (parse : Cursor → Except Diagnostic (Parsed Ty))
    (fuel : Nat) (typePosition : Bool) (c : Cursor) :
    Except Diagnostic (Parsed (PathSegment Ty)) := do
  let (name, rest) ← pathName c
  let (turbofish, argsStart) := match jointPair ':' ':' rest with
    | some (span, after) => (some span, after)
    | none => (none, rest)
  if typePosition && (group .paren argsStart).isSome then
    throw (diagnostic .unsupported argsStart.span
      "parenthesized type path arguments are outside this profile")
  if typePosition || turbofish.isSome then
    if let some (openAngle, inside) := punct '<' argsStart then
      let (items, closing) ← commaList (fun c => (punct '>' c).isSome) ", or >"
        (pathArgument parse) fuel inside
      let (closeAngle, rest) ← requirePunct '>' closing
      return (⟨name, some ⟨turbofish, openAngle, items.map Prod.fst,
        items.filterMap Prod.snd, closeAngle⟩⟩, rest)
  return (⟨name, none⟩, rest)

private def pathSteps (parse : Cursor → Except Diagnostic (Parsed Ty)) (typePosition : Bool)
    (argFuel : Nat) : Nat → Cursor → Except Diagnostic (Parsed (List (PathStep Ty)))
  | fuel, c => do
    let some (separator, after) := jointPair ':' ':' c | return ([], c)
    match fuel with
    | 0 => throw (exhausted c)
    | fuel + 1 =>
      let (segment, rest) ← pathSegment parse argFuel typePosition after
      let (steps, rest) ← pathSteps parse typePosition argFuel fuel rest
      return (⟨separator, segment⟩ :: steps, rest)

private def segmentEnd (segment : PathSegment Ty) : Nat :=
  segment.arguments.elim segment.name.span.endByte (·.closeAngle.endByte)

private def parsePath {α : Type} (single : Span → Ident → List Ty → α)
    (multiple : Span → MultiSegmentPath Ty → α) (typePosition : Bool)
    (parse : Cursor → Except Diagnostic (Parsed Ty)) (fuel : Nat) (c : Cursor) :
    Except Diagnostic (Parsed α) := do
  if let some (span, _) := jointPair ':' ':' c then
    throw (diagnostic .unsupported span "root-qualified paths are outside this profile")
  if (punct '<' c).isSome then
    throw (diagnostic .unsupported c.span "qualified paths are outside this profile")
  if !typePosition && (punct '$' c).isNone &&
      (match c.trees with | .leaf _ (.word _) :: _ => false | _ => true) then
    throw (expected c "expression")
  let (first, rest) ← pathSegment parse fuel typePosition c
  let (steps, rest) ← pathSteps parse typePosition fuel fuel rest
  let start := first.name.span.startByte
  match steps with
  | [] => return (single ⟨start, segmentEnd first⟩ first.name (first.arguments.elim [] (·.args)), rest)
  | second :: following =>
    let last := (following.getLastD second).segment
    return (multiple ⟨start, segmentEnd last⟩ ⟨first, second, following⟩, rest)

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
    if let some (span, inside, rest) := group .paren c then
      finish inside
      return (.unit span, rest)
    parsePath Ty.path Ty.multiPath true (parseTy fuel) fuel c
termination_by structural fuel _ => fuel

private abbrev Operand := { expr : Expr // IsNonAssignment expr }
private abbrev ParsedExpr := { expr : Expr // RightAssociated expr }

mutual

private def parseExpr : Nat → (statementHead : Bool) → Cursor → Except Diagnostic (Parsed ParsedExpr)
  | 0, _, c => .error (exhausted c)
  | fuel + 1, statementHead, c => do
    -- A bare block at statement position ends there unless followed by a method suffix.
    if statementHead && ((group .brace c).any fun (_, _, rest) => (methodDot rest).isNone) then
      let (block, rest) ← parseBlock fuel c
      return (⟨.block block, .operand trivial⟩, rest)
    let (lhs, rest) ← parsePrefix fuel c
    if let some (_, rest) := equals rest then
      let (rhs, rest) ← parseExpr fuel false rest
      let span := ⟨lhs.val.span.startByte, rhs.val.span.endByte⟩
      return (⟨.assign span lhs.val rhs.val, .assign lhs.property rhs.property⟩, rest)
    return (⟨lhs.val, .operand lhs.property⟩, rest)
termination_by structural fuel _ _ => fuel

private def parsePrefix : Nat → Cursor → Except Diagnostic (Parsed Operand)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if let some (amp, rest) := punct '&' c then
      let (mutability, rest) := mutability rest
      let (operand, rest) ← parsePrefix fuel rest
      return (⟨.borrow ⟨amp.startByte, operand.val.span.endByte⟩ mutability operand.val,
        trivial⟩, rest)
    if let some (star, rest) := punct '*' c then
      let (operand, rest) ← parsePrefix fuel rest
      return (⟨.deref ⟨star.startByte, operand.val.span.endByte⟩ operand.val, trivial⟩, rest)
    let (atom, rest) ← parseAtom fuel c
    parsePostfix fuel atom rest
termination_by structural fuel _ => fuel

private def parsePostfix : Nat → Operand → Cursor → Except Diagnostic (Parsed Operand)
  | 0, _, c => .error (exhausted c)
  | fuel + 1, receiver, c => do
    let parseArgs := groupList (fun c => (parseExpr fuel false c).map
      fun (arg, rest) => (arg.val, rest)) fuel
    let startByte := receiver.val.span.startByte
    if let some (span, inside, rest) := group .paren c then
      let args ← parseArgs inside
      let call := Expr.call ⟨startByte, span.endByte⟩ receiver.val args
      return ← parsePostfix fuel ⟨call, trivial⟩ rest
    let some (dotSpan, rest) := methodDot c | return (receiver, c)
    let (method, rest) ← identifier rest
    let (typeArgs, rest) ←
      if let some (colons, rest) := jointPair ':' ':' rest then do
        let (types, close, rest) ← angleList (parseTy fuel) fuel rest
        pure (some (Span.mk colons.startByte close.endByte, types), rest)
      else pure (none, rest)
    let (span, inside, rest) ← require (group .paren rest) rest "method argument group"
    let args ← parseArgs inside
    let call := Expr.methodCall ⟨startByte, span.endByte⟩ receiver.val dotSpan method typeArgs span args
    parsePostfix fuel ⟨call, trivial⟩ rest
termination_by structural fuel _ _ => fuel

private def parseAtom : Nat → Cursor → Except Diagnostic (Parsed Operand)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if let some (span, inside, rest) := group .paren c then
      if inside.trees.isEmpty then return (⟨.unit span, trivial⟩, rest)
      let (inner, remainder) ← parseExpr fuel false inside
      finish remainder
      return (⟨.paren span inner.val, trivial⟩, rest)
    if (group .brace c).isSome then
      let (block, rest) ← parseBlock fuel c
      return (⟨.block block, trivial⟩, rest)
    if let .leaf span (.decimal digits) :: rest := c.trees then
      return (⟨.natLit span digits, trivial⟩, { c with trees := rest })
    parsePath (fun span name args => ⟨.path span name args, trivial⟩)
      (fun span path => ⟨.multiPath span path, trivial⟩) false (parseTy fuel) fuel c
termination_by structural fuel _ => fuel

private def parseBlock : Nat → Cursor → Except Diagnostic (Parsed Block)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    let (span, inside, rest) ← require (group .brace c) c "brace group"
    let (stmts, tail) ← parseBlockContents fuel inside
    return (.mk span stmts tail, rest)
termination_by structural fuel _ => fuel

private def parseBlockContents : Nat → Cursor → Except Diagnostic (List Stmt × Option Expr)
  | 0, c => .error (exhausted c)
  | fuel + 1, c => do
    if c.trees.isEmpty then return ([], none)
    if let some (semi, rest) := punct ';' c then
      let (stmts, tail) ← parseBlockContents fuel rest
      return (.empty semi :: stmts, tail)
    if let some (start, rest) := word "let" c then
      let (binder, rest) ← binder rest
      let (annotation, rest) ←
        if let some (_, rest) := colon rest then
          (parseTy fuel rest).map fun (ty, rest) => (some ty, rest)
        else pure (none, rest)
      let (_, rest) ← require (equals rest) rest "="
      let (init, rest) ← parseExpr fuel false rest
      let (semi, rest) ← requirePunct ';' rest
      let (stmts, tail) ← parseBlockContents fuel rest
      return (.letBind ⟨start.startByte, semi.endByte⟩ binder annotation init.val :: stmts, tail)
    let (expr, rest) ← parseExpr fuel true c
    if rest.trees.isEmpty then return ([], some expr.val)
    let (semi, rest) ← require (punct ';' rest) rest "; or end of block"
    let (stmts, tail) ← parseBlockContents fuel rest
    return (.exprSemi ⟨expr.val.span.startByte, semi.endByte⟩ expr.val :: stmts, tail)
termination_by structural fuel _ => fuel

end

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

/-- Each descent through the grammar consumes input or enters a physical group
within a bounded number of calls. For source-produced trees, the total number
of trees is bounded by the original byte length. -/
private def budget (eofByte : Nat) : Nat :=
  8 * eofByte + 16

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

/-- Implementation of the complete-file entry point. -/
public def file (eofByte : Nat) (trees : List TokenTree) : Except Diagnostic File := do
  let items ← parseItems (budget eofByte) ⟨trees, eofByte⟩
  return ⟨⟨0, eofByte⟩, items⟩

/-- Implementation of the complete-expression entry point, with its assignment witness. -/
public def expression (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic { expr : Expr // RightAssociated expr } := do
  let (expr, rest) ← parseExpr (budget eofByte) false ⟨trees, eofByte⟩
  finish rest
  return expr

end Silmaril.Languages.Rust.Grammar.Parser
