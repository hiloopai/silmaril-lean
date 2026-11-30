module

public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust

/-- Scan raw kinds with the most recent physical opener at the head of the stack.
A close must match and pop that opener. `none` signals an unexpected or mismatched
close, and the final stack records any unclosed openers. All other raw kinds leave
the stack alone, including doc comments and lifetimes. -/
@[expose] public def scanPhysicalDelimiters : List RawKind → List Delimiter → Option (List Delimiter)
  | [], stack => some stack
  | .openDelim delim :: rest, stack => scanPhysicalDelimiters rest (delim :: stack)
  | .closeDelim _ :: _, [] => none
  | .closeDelim delim :: rest, opener :: stack =>
    if opener = delim then scanPhysicalDelimiters rest stack else none
  | _ :: rest, stack => scanPhysicalDelimiters rest stack

end Silmaril.Languages.Rust
