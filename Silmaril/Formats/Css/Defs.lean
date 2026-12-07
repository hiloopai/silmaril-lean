module

public import Silmaril.Formats.Css.Parser.Defs

/-! # CSS Syntax Level 3 from bytes

Partial functions from bytes to the CSS syntax trees of
`Silmaril.Formats.Css.Syntax`, one per entry point of §5.4. They are the
adapters for a generic bytes-to-AST parser interface: each is meant to be read
as the graph relation `fun bytes ast => parse bytes = some ast`.

* `parse?` (§5.4.3, "parse a stylesheet") decodes per §3.2 and is `none`
  exactly when `Decode.sniff` reports an unsupported encoding (a UTF-16 byte
  order mark or an `@charset` label of a legacy encoding). CSS error recovery
  makes it total on every other byte string.
* The other entry points take a CSS string, given here as UTF-8 bytes; they
  are `none` exactly when §5.4 returns a syntax error.

Every adapter uses `Validity.generic`; the code point entry points of
`Silmaril.Formats.Css.Parser` take any `Validity`. The `…WithDiagnostics`
variants also return the parse errors of §4.3 and §5.5.
-/

@[expose] public section

namespace Silmaril.Formats.Css

abbrev Bytes := List UInt8

/-- §5.4.3 Parse a stylesheet from bytes, with its parse errors. -/
def parseStylesheetWithDiagnostics (bytes : Bytes) :
    Except Decode.Unsupported (Parser.Parsed Stylesheet) :=
  (Decode.stylesheet bytes).map Parser.parseStylesheet

/-- §5.4.3 Parse a stylesheet from bytes. -/
def parse? (bytes : Bytes) : Option Stylesheet :=
  match parseStylesheetWithDiagnostics bytes with
  | .ok r => some r.value
  | .error _ => none

/-- §5.4.4 Parse a stylesheet's contents from UTF-8 bytes. -/
def parseStylesheetContents? (bytes : Bytes) : Option (List Rule) :=
  some (Parser.parseStylesheetContents (Decode.string bytes)).value

/-- §5.4.5 Parse a block's contents (of a qualified rule, as in a `style`
    attribute) from UTF-8 bytes. -/
def parseBlockContents? (bytes : Bytes) : Option (List BlockItem) :=
  some (Parser.parseBlockContents (Decode.string bytes)).value

/-- §5.4.6 Parse a rule from UTF-8 bytes. -/
def parseRule? (bytes : Bytes) : Option Rule :=
  (Parser.parseRule (Decode.string bytes)).value

/-- §5.4.7 Parse a declaration from UTF-8 bytes. -/
def parseDeclaration? (bytes : Bytes) : Option Declaration :=
  (Parser.parseDeclaration (Decode.string bytes)).value

/-- §5.4.8 Parse a component value from UTF-8 bytes. -/
def parseComponentValue? (bytes : Bytes) : Option ComponentValue :=
  (Parser.parseComponentValue (Decode.string bytes)).value

/-- §5.4.9 Parse a list of component values from UTF-8 bytes. -/
def parseListOfComponentValues? (bytes : Bytes) : Option (List ComponentValue) :=
  some (Parser.parseListOfComponentValues (Decode.string bytes)).value

/-- §5.4.10 Parse a comma-separated list of component values from UTF-8 bytes. -/
def parseCommaSeparatedListOfComponentValues? (bytes : Bytes) :
    Option (List (List ComponentValue)) :=
  some (Parser.parseCommaSeparatedListOfComponentValues (Decode.string bytes)).value

/-- §4 Tokenize a stylesheet given as bytes. -/
def tokenize? (bytes : Bytes) : Option Tokenizer.Result :=
  match Decode.stylesheet bytes with
  | .ok chars => some (Tokenizer.tokenize chars)
  | .error _ => none

end Silmaril.Formats.Css
