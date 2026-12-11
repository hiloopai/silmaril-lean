module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import Silmaril.Languages.Rust.Grammar.Attribute
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Visibility.Defs

/-! # Rust 2024 extern-block grammar with shared parameter and type parsers

See the [extern-block contract](../../../../../docs/projects/compilers/rust-extern-blocks.md)
for the supported fragment and the shared item dispatcher seam.
-/

namespace Silmaril.Languages.Rust.Grammar

/-- The identifier and type prefixes needed by foreign declarations. Both
receive the EOF of the region they parse and leave the following siblings. -/
public structure ForeignMemberParsers where
  ident : Nat → List TokenTree → Except Diagnostic (Ident × List TokenTree)
  ty : Nat → List TokenTree → Except Diagnostic (Ty × List TokenTree)

variable (parsers : ForeignMemberParsers)

private def expected (eofByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
    "expected " ++ what⟩

private def unsupported (span : Span) (message : String) : Diagnostic :=
  ⟨.parse, .unsupported, span, none, message⟩

private def parseAbi (trees : List TokenTree) :
    Except Diagnostic (Option ExternAbi × List TokenTree) :=
  match trees with
  | .leaf span (.literal kind spelling) :: rest => do
    -- In lexed tokens an identifier suffix cannot end in a quote or hash.
    let unsuffixed ← match kind with
      | .string => pure (spelling.back == '"')
      | .rawString => pure (spelling.back == '"' || spelling.back == '#')
      | _ => throw (unsupported span "expected a string literal for the extern ABI")
    if unsuffixed then
      return (some ⟨span, spelling⟩, rest)
    throw (unsupported span "an extern ABI string cannot have a suffix")
  | _ => .ok (none, trees)

private def parseForeignParamPattern (eofByte : Nat) :
    List TokenTree → Except Diagnostic (ForeignParamPattern × List TokenTree)
  | .leaf span (.word "_") :: rest => .ok (.wildcard span, rest)
  | .leaf span (.word "mut") :: rest => do
    let (name, _) ← parsers.ident eofByte rest
    throw (unsupported ⟨span.startByte, name.span.endByte⟩
      "mutable bindings are not allowed in foreign function parameters")
  | trees@(.leaf _ (.word _) :: _) => do
    let (name, rest) ← parsers.ident eofByte trees
    return (.named name, rest)
  | trees => .error (expected eofByte trees "foreign parameter name or _")

private def parseForeignParam (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignParam × List TokenTree) := do
  let (pattern, rest) ← parseForeignParamPattern parsers eofByte trees
  if (splitSimplePathSeparator rest).isSome then
    throw (expected eofByte rest ":")
  let .leaf colonSpan (.punct ':' _) :: afterColon := rest
    | throw (expected eofByte rest ":")
  let (ty, rest) ← parsers.ty eofByte afterColon
  return (⟨⟨pattern.span.startByte, ty.span.endByte⟩, pattern, colonSpan, ty, none, []⟩, rest)

private def addForeignParamName (seen : List String) :
    ForeignParamPattern → Except Diagnostic (List String)
  | .wildcard _ => .ok seen
  | .named name =>
    if name.text ∈ seen then
      .error ⟨.parse, .expected, name.span, none, "duplicate parameter name"⟩
    else .ok (name.text :: seen)

private def foreignVariadicDots : List TokenTree → Option ForeignVariadic
  | .leaf first (.punct '.' .joint) :: .leaf second (.punct '.' .joint) ::
      .leaf third (.punct '.' _) :: rest =>
    match rest with
    | [] => some ⟨first, second, third, none, none, []⟩
    | [.leaf comma (.punct ',' _)] => some ⟨first, second, third, some comma, none, []⟩
    | _ => none
  | _ => none

private def foreignVariadicSuffix (eofByte : Nat) : List TokenTree → Option ForeignVariadic
  | first :: .leaf colon (.punct ':' _) :: rest => do
    let marker ← foreignVariadicDots rest
    let .ok (pattern, []) := parseForeignParamPattern parsers eofByte [first] | none
    return {marker with binder := some ⟨pattern, colon⟩}
  | trees => foreignVariadicDots trees

private def parseForeignParams (eofByte : Nat) :
    Nat → List String → List TokenTree → Except Diagnostic (List ForeignParam × Option ForeignVariadic)
  | _, _, [] => .ok ([], none)
  | 0, _, tree :: _ => .error (unsupported tree.span "parser recursion budget exhausted")
  | fuel + 1, seen, tree :: trees => do
    let (attrs, input) ← ItemSequence.parseOuterAttrs eofByte (tree :: trees)
    if let some marker := foreignVariadicSuffix parsers eofByte input then
      return ([], some {marker with outerAttrs := attrs})
    let (param, rest) ← parseForeignParam parsers eofByte input
    let param := {param with outerAttrs := attrs}
    let seen ← addForeignParamName seen param.pattern
    match rest with
    | [] => return ([param], none)
    | .leaf span (.punct ',' _) :: rest => do
      let (params, marker) ← parseForeignParams eofByte fuel seen rest
      return ({param with commaSpan := some span} :: params, marker)
    | _ => throw (expected eofByte rest ",")

private def parseForeignReturnType (eofByte : Nat) :
    List TokenTree → Except Diagnostic (Option (Span × Ty) × List TokenTree)
  | .leaf left (.punct '-' .joint) :: .leaf right (.punct '>' _) :: rest => do
    let (ty, rest) ← parsers.ty eofByte rest
    return (some (⟨left.startByte, right.endByte⟩, ty), rest)
  | trees@(.leaf _ (.punct '-' _) :: _) => .error (expected eofByte trees "->")
  | trees => .ok (none, trees)

private def checkForeignVariadicAbi (allowVariadic : Bool) : Option ForeignVariadic → Except Diagnostic Unit
  | none => .ok ()
  | some marker =>
    if allowVariadic then .ok ()
    else .error (unsupported marker.span "variadic parameters require a supported C-family ABI spelling")

private def parseForeignFunction (allowVariadic : Bool) (eofByte : Nat) (keywordSpan : Span)
    (trees : List TokenTree) :
    Except Diagnostic (ForeignDeclaration × Span × List TokenTree) := do
  let (name, rest) ← parsers.ident eofByte trees
  let (lifetimeParams, rest) ← parseForeignLifetimeParamsPrefix eofByte rest
  let .group .paren openParen closeParen children :: rest := rest
    | throw (expected eofByte rest "parameter group")
  let (params, marker) ← parseForeignParams parsers closeParen.startByte children.length [] children
  checkForeignVariadicAbi allowVariadic marker
  let (returnType, rest) ← parseForeignReturnType parsers eofByte rest
  let (lifetimeWhere, rest) ← parseForeignWherePrefix eofByte (parsers.ty eofByte) (parsers.ident eofByte) rest
  match rest with
  | .leaf semiSpan (.punct ';' _) :: suffix =>
    return (.function ⟨keywordSpan, name, openParen, closeParen, params, returnType, marker,
      lifetimeParams, lifetimeWhere⟩, semiSpan, suffix)
  | tree@(.group .brace ..) :: _ =>
    throw (unsupported tree.span "a foreign function declaration must end with a semicolon")
  | _ => throw (expected eofByte rest ";")

private def splitForeignStaticMut : List TokenTree → Option Span × List TokenTree
  | .leaf span (.word "mut") :: rest => (some span, rest)
  | trees => (none, trees)

private def parseForeignStatic (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (ForeignDeclaration × Span × List TokenTree) := do
  let (mutSpan, rest) := splitForeignStaticMut trees
  let (name, rest) ← parsers.ident eofByte rest
  if (splitSimplePathSeparator rest).isSome then
    throw (expected eofByte rest ":")
  let .leaf colonSpan (.punct ':' _) :: afterColon := rest
    | throw (expected eofByte rest ":")
  let (ty, rest) ← parsers.ty eofByte afterColon
  let .leaf semiSpan (.punct ';' _) :: suffix := rest
    | throw (expected eofByte rest ";")
  return (.static keywordSpan mutSpan name colonSpan ty, semiSpan, suffix)

private def splitForeignSafety : List TokenTree → Option ForeignSafety × List TokenTree
  | .leaf span (.word "safe") :: rest => (some (.safe span), rest)
  | .leaf span (.word "unsafe") :: rest => (some (.«unsafe» span), rest)
  | trees => (none, trees)

private def parseForeignDeclaration (allowVariadic : Bool) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignDeclaration × Span × List TokenTree) :=
  match trees with
  | .leaf span (.word "fn") :: afterFn => parseForeignFunction parsers allowVariadic eofByte span afterFn
  | .leaf span (.word "static") :: afterStatic => parseForeignStatic parsers eofByte span afterStatic
  | _ => throw (expected eofByte trees "a foreign fn or static declaration")

private def foreignMacroTerminator (eofByte : Nat) (delimiter : Delimiter)
    (trees : List TokenTree) : Except Diagnostic (Option Span × List TokenTree) :=
  match delimiter, trees with
  | .brace, _ => .ok (none, trees)
  | _, .leaf semiSpan (.punct ';' _) :: rest => .ok (some semiSpan, rest)
  | _, _ => .error (expected eofByte trees "; after foreign macro invocation")

private def rejectForeignMacroVisibility : Option Visibility → Except Diagnostic Unit
  | none => .ok ()
  | some visibility =>
    let span := match visibility with
      | .pub span => span
      | .restricted pubSpan _ _ _ closeSpan | .restrictedIn pubSpan _ _ _ closeSpan =>
        ⟨pubSpan.startByte, closeSpan.endByte⟩
    .error (unsupported span "visibility is not allowed on foreign macro invocations")

private def parseForeignMember (allowVariadic : Bool) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignMember × List TokenTree) := do
  let (outerAttrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  let (visibility, input) ← parseVisibilityPrefix rest
  let (safety, afterSafety) := splitForeignSafety input
  match parseForeignDeclaration parsers allowVariadic eofByte afterSafety with
  | .ok (declaration, semiSpan, suffix) =>
    let start := input.head?.elim eofByte (·.span.startByte)
    return (.declaration ⟨⟨start, semiSpan.endByte⟩, outerAttrs, safety, declaration, semiSpan, visibility⟩, suffix)
  | .error declarationError =>
    -- Try the original input, since `safe` can be a path segment.
    match parseBareMacroInvocationPrefix eofByte input with
    | .error _ => throw declarationError
    | .ok (invocation, rest) =>
      rejectForeignMacroVisibility visibility
      let (semi, suffix) ← foreignMacroTerminator eofByte invocation.payload.delimiter rest
      return (.macroInvocation ⟨outerAttrs, invocation, semi⟩, suffix)

private def parseForeignMembers (allowVariadic : Bool) (eofByte : Nat) :
    Nat → List TokenTree → List ForeignMember → Except Diagnostic (List ForeignMember)
  | _, [], itemsRev => .ok itemsRev.reverse
  | 0, tree :: _, _ => .error (unsupported tree.span "parser recursion budget exhausted")
  | fuel + 1, trees, itemsRev => do
    let (item, rest) ← parseForeignMember parsers allowVariadic eofByte trees
    parseForeignMembers allowVariadic eofByte fuel rest (item :: itemsRev)

private def parseExternInnerAttrs (eofByte : Nat) :
    List TokenTree → Except Diagnostic (List Attribute × List TokenTree)
  | hash@(.leaf _ (.punct '#' _)) :: bang@(.leaf _ (.punct '!' _)) ::
      bracket@(.group .bracket ..) :: rest => do
    let some (attr, []) ← parseAttributePrefix eofByte [hash, bang, bracket]
      | throw (expected eofByte [hash, bang, bracket] "an inner attribute")
    let (attrs, suffix) ← parseExternInnerAttrs eofByte rest
    return (attr :: attrs, suffix)
  | .leaf _ (.punct '#' _) :: .leaf _ (.punct '!' _) :: rest =>
    .error (expected eofByte rest "attribute brackets")
  | trees => .ok ([], trees)

/-- Parse one undecorated `unsafe extern` block from source-produced grouped
tokens. The closing brace supplies child EOF for leading inner attributes and
members. All following siblings are returned verbatim. `eofByte` is the end
of the enclosing sibling region. -/
public def parseExternBlockPrefixWith (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ExternBlock × List TokenTree) := do
  let .leaf unsafeSpan (.word "unsafe") :: afterUnsafe := trees
    | throw (expected eofByte trees "unsafe")
  let .leaf externSpan (.word "extern") :: afterExtern := afterUnsafe
    | throw (expected eofByte afterUnsafe "extern")
  let (abi, rest) ← parseAbi afterExtern
  let .group .brace openBrace closeBrace children :: suffix := rest
    | throw (expected eofByte rest "extern block braces")
  let (attrs, members) ← parseExternInnerAttrs closeBrace.startByte children
  let body ← parseForeignMembers parsers (supportsForeignVariadicAbi abi)
    closeBrace.startByte members.length members []
  return (⟨⟨unsafeSpan.startByte, closeBrace.endByte⟩, unsafeSpan, externSpan, abi,
    openBrace, closeBrace, body, attrs⟩, suffix)

end Silmaril.Languages.Rust.Grammar
