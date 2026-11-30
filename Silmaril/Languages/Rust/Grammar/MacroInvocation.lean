module

public import Silmaril.Languages.Rust.Grammar.SimplePath

/-!
# Unexpanded Rust 2024 macro invocations

This parses the `MacroInvocation` production from the
[Rust 1.85.0 Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md#macro-invocation).
The payload retains the grouped source tokens verbatim, including the
grouping layer's doc-comment projection. Item and statement terminators
belong to the surrounding `MacroInvocationSemi` production.
-/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- The delimiter pair and opaque token trees of one invocation. -/
structure MacroPayload where
  delimiter : Delimiter
  openSpan : Span
  closeSpan : Span
  trees : List TokenTree
  deriving Repr

/-- A simple path, bang, and payload as written in the source. The invocation
span runs from the start of the path to the end of the closing delimiter. -/
structure MacroInvocation where
  span : Span
  path : SimplePath
  bangSpan : Span
  payload : MacroPayload
  deriving Repr

end Silmaril.Languages.Rust

end

namespace Silmaril.Languages.Rust.Grammar

private def expectedMacro (eofByte : Nat) (trees : List TokenTree) (what : String) :
    Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
    "expected " ++ what⟩

/-- Parse one invocation from grouped source siblings and return the original
remaining siblings, including any semicolon. `eofByte` is the byte offset at
the end of this list's source context, such as the start of an enclosing close. -/
public def parseBareMacroInvocationPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (MacroInvocation × List TokenTree) := do
  let (path, rest) ← parseSimplePathPrefix eofByte trees
  match rest with
  | .leaf bangSpan (.punct '!' .joint) :: .leaf eqSpan (.punct '=' _) :: _ =>
    throw ⟨.parse, .expected, ⟨bangSpan.startByte, eqSpan.endByte⟩, none,
      "expected macro invocation bang"⟩
  | .leaf bangSpan (.punct '!' _) :: afterBang =>
    match afterBang with
    | .group delimiter openSpan closeSpan children :: suffix =>
      return (⟨⟨path.span.startByte, closeSpan.endByte⟩, path, bangSpan,
        ⟨delimiter, openSpan, closeSpan, children⟩⟩, suffix)
    | _ => throw (expectedMacro eofByte afterBang "macro invocation delimiter group")
  | _ => throw (expectedMacro eofByte rest "macro invocation bang")

end Silmaril.Languages.Rust.Grammar
