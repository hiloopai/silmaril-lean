module

public import Silmaril.Formats.JsonWire.Grammar.Defs

/-! The payload-bearing token interface of the existing RFC 8259 reader. -/

@[expose] public section

namespace Silmaril.Formats.JsonWire.Tokens

abbrev Token := Internal.Token

/-- Punctuation and decoded payloads in tree order. Trivia and spelling are omitted. -/
abbrev print (tree : Ast) : List Token := Internal.printedTokens tree

/-- UTF-8 decoding followed by the RFC lexer. No structural checks are performed. -/
def lex? (bytes : Bytes) : Option (List Token) := do
  let text ← String.fromUTF8? bytes.data
  Internal.tokensOf text.toList

/-- The shared token type also has constructors used only by JSON5. -/
def isRfc : Token → Bool
  | .identifier .. | .number (.infinity _) | .number .nan => false
  | _ => true

/-- Parse one value. Only the consumed prefix must consist of RFC tokens.
This excludes synthetic identifiers that the shared parser interprets as literals. -/
def parsePrefix? (ts : List Token) : Option (Ast × List Token) := do
  let (v, rest) ← Internal.value? .rfc8259 (2 * ts.length + 1) ts
  if !(ts.take (ts.length - rest.length)).all isRfc then none else do
    let tree ← mapNumbers? (fun | .finite d => some d | _ => none) v
    return (tree, rest)

/-- A document contains exactly one value. -/
def parse? (ts : List Token) : Option Ast := do
  let (v, rest) ← parsePrefix? ts
  if rest.isEmpty then some v else none

end Silmaril.Formats.JsonWire.Tokens
