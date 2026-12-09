module

public import Silmaril.Languages.Rust.Syntax.LocalBlock.Defs
public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Defs
public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Languages.Rust.Grammar

private def atInput (eof : Nat) (trees : List TokenTree) : Span :=
  trees.head?.elim ⟨eof, eof⟩ TokenTree.span

private def localExpected (eof : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, atInput eof trees, none, "expected " ++ what⟩

private def localUnsupported (eof : Nat) (trees : List TokenTree) (message : String) : Diagnostic :=
  ⟨.parse, .unsupported, atInput eof trees, none, message⟩

/-- The four unraw declaration keywords selected at this block boundary. -/
@[expose] public def localDeclarationHead : List TokenTree → Bool
  | .leaf _ (.word name) :: _ => ["fn", "struct", "enum", "use"].contains name
  | _ => false

/-- Only a checked simple path followed by a bare bang commits. In particular,
`!=` is not a macro head. The subsequent delimiter read is not speculative. -/
@[expose] public def localMacroBang : List TokenTree → Bool
  | .leaf _ (.punct '!' .joint) :: .leaf _ (.punct '=' _) :: _ => false
  | .leaf _ (.punct '!' _) :: _ => true
  | _ => false

/-- Postfix macro expression continuations are outside the statement slice. -/
@[expose] public def localMacroPostfix : List TokenTree → Bool
  | .leaf _ (.punct '.' _) :: _ | .leaf _ (.punct '?' _) :: _ => true
  | _ => false

private def selectedDeclaration : Item → Option LocalDeclaration
  | .fnItem f => some (.function f)
  | .structItem s => some (.structItem s)
  | .genericStructItem s => some (.genericStruct s)
  | .genericUnitStructItem s => some (.genericUnitStruct s)
  | .enumItem e => some (.enumItem e)
  | .genericEnumItem e => some (.genericEnum e)
  | .useItem u => some (.useItem u)
  | .useTreeItem u => some (.useTree u)
  | _ => none

/-- Exact local declaration delegate, including its existing item decoration. -/
public def LocalDeclarationPrefix (eof : Nat) (trees : List TokenTree) (value : Decorated LocalDeclaration)
    (rest : List TokenTree) : Prop :=
  ∃ item, parseItemPrefix eof trees = .ok (⟨value.decoration, item⟩, rest) ∧ selectedDeclaration item = some value.value

private def parseLocalDeclaration (eof : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated LocalDeclaration × List TokenTree) := do
  let (item, rest) ← parseItemPrefix eof trees
  let some value := selectedDeclaration item.value
    | throw (localUnsupported eof trees "expected a selected local declaration")
  return (⟨item.decoration, value⟩, rest)

private def macroHead (eof : Nat) (trees : List TokenTree) : Bool :=
  match parseSimplePathPrefix eof trees with
  | .ok (_, rest) => localMacroBang rest
  | .error _ => false

private def parseMacroEnd (eof : Nat) (delimiter : Delimiter) (trees : List TokenTree) :
    Except Diagnostic (Option Span × List TokenTree) := do
  if let .leaf span (.punct ';' _) :: rest := trees then
    return (some span, rest)
  if delimiter == .brace && !localMacroPostfix trees then return (none, trees)
  throw (localUnsupported eof trees "macro expressions are outside the selected local block; expected a statement terminator")

private def parseLocalMacro (eof : Nat) (dec : ItemDecoration) (trees : List TokenTree) :
    Except Diagnostic (LocalMacroStatement × List TokenTree) := do
  if dec.visibility.isSome then
    throw (localUnsupported eof trees "visibility is outside local macro statements")
  let (inv, rest) ← parseBareMacroInvocationPrefix eof trees
  let (semi, rest) ← parseMacroEnd eof inv.payload.delimiter rest
  return (⟨dec.outerAttrs, inv, semi⟩, rest)

/-- Which delegate owns the current sibling. Selected declarations and
macros commit only after successful decoration and a checked written head. -/
public inductive LocalDispatch where
  | legacy
  | declaration
  | macroStatement (decoration : ItemDecoration) (input : List TokenTree)

/-- This decision reads no tokens from the legacy branch. In particular a
failed decoration probe leaves the legacy diagnostics to the legacy parser. -/
public def selectLocalDispatch (eof : Nat) (trees : List TokenTree) : LocalDispatch :=
  match parseItemDecorationPrefix eof trees with
  | .error _ => .legacy
  | .ok (dec, input) =>
    if localDeclarationHead input then .declaration
    else if macroHead eof input then .macroStatement dec input
    else .legacy

private def parseLocalEntry (fuel eof : Nat) (trees : List TokenTree) :
    Except Diagnostic (Sum (Option Expr) (LocalBlockEntry × List TokenTree)) := do
  match selectLocalDispatch eof trees with
  | .legacy =>
    return match ← Parser.legacyBlockEntryPrefix fuel eof trees with
    | .inl tail => .inl tail
    | .inr (stmt, rest) => .inr (.legacy stmt, rest)
  | .declaration =>
    let (item, rest) ← parseLocalDeclaration eof trees
    return .inr (.declaration item, rest)
  | .macroStatement decoration input =>
    let (item, rest) ← parseLocalMacro eof decoration input
    return .inr (.macroStatement item, rest)

private def parseLocalContents (eof : Nat) :
    Nat → List TokenTree → Except Diagnostic (List LocalBlockEntry × Option Expr)
  | 0, trees => .error (localUnsupported eof trees "parser recursion budget exhausted")
  | fuel + 1, trees => do
    match ← parseLocalEntry fuel eof trees with
    | .inl tail => return ([], tail)
    | .inr (stmt, rest) =>
      let (entries, tail) ← parseLocalContents eof fuel rest
      return (stmt :: entries, tail)

/-- Parse one physical block at explicit fuel, retaining its original outer
suffix. The contents use the start of the closing brace as EOF. -/
public def parseSelectedLocalBlockPrefixWithFuel (fuel eof : Nat) (trees : List TokenTree) :
    Except Diagnostic (LocalBlock × List TokenTree) := do
  match fuel, trees with
  | 0, _ => throw (localUnsupported eof trees "parser recursion budget exhausted")
  | n + 1, .group .brace opening closing children :: rest =>
    let (entries, tail) ← parseLocalContents closing.startByte n children
    return (⟨opening, closing, entries, tail⟩, rest)
  | _ + 1, _ => throw (localExpected eof trees "brace group")

/-- Parse the entire grouped slice as one selected block. -/
public def parseSelectedLocalBlock (stream : TokenStream) : Except Diagnostic LocalBlock := do
  let (block, rest) ← parseSelectedLocalBlockPrefixWithFuel (8 * stream.eofByte + 16) stream.eofByte stream.trees
  if !rest.isEmpty then throw (localExpected stream.eofByte rest "end of input")
  return block

/-- A checked simple path with the original bare-bang suffix. No macro parser
or evaluation appears in the head test. -/
public def LocalMacroHead (eof : Nat) (trees : List TokenTree) : Prop :=
  ∃ path rest, parseSimplePathPrefix eof trees = .ok (path, rest) ∧ localMacroBang rest = true

/-- The disjoint written head partition, before reading a committed body. -/
public inductive LocalDispatchPrefix (eof : Nat) (trees : List TokenTree) : LocalDispatch → Prop where
  | undecoratedError {d : Diagnostic} (read : parseItemDecorationPrefix eof trees = .error d) :
      LocalDispatchPrefix eof trees .legacy
  | ordinary {dec : ItemDecoration} {input : List TokenTree}
      (read : parseItemDecorationPrefix eof trees = .ok (dec, input))
      (notDecl : localDeclarationHead input = false) (notMacro : ¬ LocalMacroHead eof input) :
      LocalDispatchPrefix eof trees .legacy
  | declaration {dec : ItemDecoration} {input : List TokenTree}
      (read : parseItemDecorationPrefix eof trees = .ok (dec, input)) (decl : localDeclarationHead input = true) :
      LocalDispatchPrefix eof trees .declaration
  | macroStatement {dec : ItemDecoration} {input : List TokenTree}
      (read : parseItemDecorationPrefix eof trees = .ok (dec, input))
      (notDecl : localDeclarationHead input = false) (macroHead : LocalMacroHead eof input) :
      LocalDispatchPrefix eof trees (.macroStatement dec input)

/-- Any delimiter can own a written semicolon. An unterminated brace ends a
statement only without a postfix continuation or a semicolon to consume. -/
public inductive LocalMacroEnd : Delimiter → List TokenTree → Option Span → List TokenTree → Prop where
  | semi {delim : Delimiter} {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      LocalMacroEnd delim (.leaf span (.punct ';' spacing) :: rest) (some span) rest
  | brace {trees : List TokenTree}
      (noSemi : ∀ span spacing rest, trees ≠ .leaf span (.punct ';' spacing) :: rest)
      (notPostfix : localMacroPostfix trees = false) : LocalMacroEnd .brace trees none trees

/-- One forward contents step. Legacy declarations, expressions and extern
blocks use the existing grammar; macros use the independent invocation relation. -/
public inductive LocalEntrySyntax (fuel eof : Nat) (trees : List TokenTree) :
    Sum (Option Expr) (LocalBlockEntry × List TokenTree) → Prop where
  | tail {value : Option Expr} (dispatch : LocalDispatchPrefix eof trees .legacy)
      (read : Parser.legacyBlockEntryPrefix fuel eof trees = .ok (.inl value)) :
      LocalEntrySyntax fuel eof trees (.inl value)
  | legacy {stmt : Stmt} {rest : List TokenTree} (dispatch : LocalDispatchPrefix eof trees .legacy)
      (read : Parser.legacyBlockEntryPrefix fuel eof trees = .ok (.inr (stmt, rest))) :
      LocalEntrySyntax fuel eof trees (.inr (.legacy stmt, rest))
  | declaration {value : Decorated LocalDeclaration} {rest : List TokenTree}
      (dispatch : LocalDispatchPrefix eof trees .declaration)
      (read : LocalDeclarationPrefix eof trees value rest) :
      LocalEntrySyntax fuel eof trees (.inr (.declaration value, rest))
  | macroStatement {dec : ItemDecoration} {input afterGroup rest : List TokenTree}
      {inv : MacroInvocation} {semi : Option Span}
      (dispatch : LocalDispatchPrefix eof trees (.macroStatement dec input)) (visibility : dec.visibility = none)
      (invocation : BareMacroInvocationPrefix input inv afterGroup)
      (ending : LocalMacroEnd inv.payload.delimiter afterGroup semi rest) :
      LocalEntrySyntax fuel eof trees (.inr (.macroStatement ⟨dec.outerAttrs, inv, semi⟩, rest))

/-- Forward mixed contents at an explicit budget, including the final empty
step or the existing expression tail. -/
public inductive LocalBlockContents (eof : Nat) :
    Nat → List TokenTree → List LocalBlockEntry → Option Expr → Prop where
  | finish {fuel : Nat} {trees : List TokenTree} {tail : Option Expr}
      (step : LocalEntrySyntax fuel eof trees (.inl tail)) :
      LocalBlockContents eof (fuel + 1) trees [] tail
  | cons {fuel : Nat} {trees rest : List TokenTree} {entry : LocalBlockEntry}
      {entries : List LocalBlockEntry} {tail : Option Expr}
      (step : LocalEntrySyntax fuel eof trees (.inr (entry, rest)))
      (next : LocalBlockContents eof fuel rest entries tail) :
      LocalBlockContents eof (fuel + 1) trees (entry :: entries) tail

/-- Physical braces own the complete contents; outer siblings are unchanged. -/
public inductive SelectedLocalBlockPrefix : Nat → List TokenTree → LocalBlock → List TokenTree → Prop where
  | brace {fuel : Nat} {opening closing : Span} {children rest : List TokenTree}
      {entries : List LocalBlockEntry} {tail : Option Expr}
      (body : LocalBlockContents closing.startByte fuel children entries tail) :
      SelectedLocalBlockPrefix (fuel + 1) (.group .brace opening closing children :: rest)
        ⟨opening, closing, entries, tail⟩ rest

/-- The complete grouped entry derives a block with no remaining siblings. -/
public def SelectedLocalBlockSyntax (stream : TokenStream) (block : LocalBlock) : Prop :=
  SelectedLocalBlockPrefix (8 * stream.eofByte + 16) stream.trees block []

end Silmaril.Languages.Rust.Grammar
