module

public import Silmaril.Languages.Rust.Token.Defs
import Silmaril.Languages.Rust.Grammar.Words

/-!
# Rust 2024 simple paths

The [Rust 1.85.0 Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md#simple-paths)
admits identifiers and path keywords in `SimplePath`. This source fragment
admits optional leading `::` and the keywords `crate`, `self`, and `super`.
The macro-only `$crate` segment is outside the source fragment.
-/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- One segment as written, including any raw identifier marker. -/
structure SimplePathSegment where
  span : Span
  spelling : String
  deriving Repr

/-- A joint `::` and the segment it introduces. -/
structure SimplePathStep where
  separatorSpan : Span
  segment : SimplePathSegment
  deriving Repr

/-- An unresolved simple path, from its optional root through its last segment. -/
structure SimplePath where
  span : Span
  leadingColonColon : Option Span
  head : SimplePathSegment
  tail : List SimplePathStep
  deriving Repr

end Silmaril.Languages.Rust

end

namespace Silmaril.Languages.Rust.Grammar

private def isPathSegment (spelling : String) : Bool :=
  match rawIdentText spelling with
  | some text => !text.isEmpty && text != "_" && !isForbiddenRawIdent text
  | none => ["crate", "self", "super"].contains spelling ||
      (!spelling.isEmpty && spelling != "_" && !isRust2024Reserved spelling)

private def expectedPathSegment (span : Span) (description : String) : Diagnostic :=
  ⟨.parse, .expected, span, none, "expected " ++ description⟩

private def pathSegment (description : String) (tree : TokenTree) :
    Except Diagnostic SimplePathSegment := do
  if let .leaf span (.word spelling) := tree then
    if isPathSegment spelling then return ⟨span, spelling⟩
  throw (expectedPathSegment tree.span description)

private def pathSeparatorSpan : TokenTree → TokenTree → Option Span
  | .leaf left (.punct ':' .joint), .leaf right (.punct ':' _) =>
    some ⟨left.startByte, right.endByte⟩
  | _, _ => none

/-- Take a joint `::` from the front of a source sibling list, if present. -/
public def splitSimplePathSeparator : List TokenTree → Option (Span × List TokenTree)
  | left :: right :: rest => (pathSeparatorSpan left right).map (·, rest)
  | _ => none

private def pathTail (eofByte : Nat) (description : String) (isTerminal : TokenTree → Bool) :
    List TokenTree →
    Except Diagnostic (List SimplePathStep × List TokenTree)
  | left :: right :: rest => do
    let some separatorSpan := pathSeparatorSpan left right | return ([], left :: right :: rest)
    let tree :: rest := rest | throw (expectedPathSegment ⟨eofByte, eofByte⟩ description)
    if isTerminal tree then return ([], left :: right :: tree :: rest)
    let segment ← pathSegment description tree
    let (tail, suffix) ← pathTail eofByte description isTerminal rest
    return (⟨separatorSpan, segment⟩ :: tail, suffix)
  | rest => .ok ([], rest)

/-- Like `parseSimplePathPrefix`, but leaves a joint `::` and the remaining
siblings untouched when it follows a segment and the next tree is a terminal.
A leading `::` still requires a first segment. -/
public def parseSimplePathPrefixBefore (eofByte : Nat) (trees : List TokenTree)
    (isTerminal : TokenTree → Bool) (segmentDescription : String) :
    Except Diagnostic (SimplePath × List TokenTree) := do
  let (leading, rest) := match splitSimplePathSeparator trees with
    | some (span, rest) => (some span, rest)
    | none => (none, trees)
  let tree :: rest := rest | throw (expectedPathSegment ⟨eofByte, eofByte⟩ segmentDescription)
  let head ← pathSegment segmentDescription tree
  let (tail, rest) ← pathTail eofByte segmentDescription isTerminal rest
  let startByte := leading.elim head.span.startByte Span.startByte
  let endByte := tail.getLast?.elim head.span.endByte (fun step => step.segment.span.endByte)
  return (⟨⟨startByte, endByte⟩, leading, head, tail⟩, rest)

/-- Parse one simple path and return its original remaining siblings. The
caller supplies grouped source siblings and the EOF byte offset for the list.
Once a joint `::` is consumed, a following segment is required. The description
names the expected segment in a diagnostic. -/
public def parseSimplePathPrefix (eofByte : Nat) (trees : List TokenTree)
    (segmentDescription : String := "simple path segment") :
    Except Diagnostic (SimplePath × List TokenTree) :=
  parseSimplePathPrefixBefore eofByte trees (fun _ => false) segmentDescription

end Silmaril.Languages.Rust.Grammar
