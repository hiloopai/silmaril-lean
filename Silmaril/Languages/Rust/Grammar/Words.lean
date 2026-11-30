module

/-! # Rust 2024 grouped word classifiers -/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- Rust 2024 strict and reserved keywords. Weak keywords are contextual. -/
def isRust2024Reserved (text : String) : Bool :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn",
   "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
   "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
   "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do",
   "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try",
   "gen"].contains text

/-- Remove a written `r#` prefix from a grouped word. -/
def rawIdentText (spelling : String) : Option String :=
  match spelling.toList with
  | 'r' :: '#' :: name => some (String.ofList name)
  | _ => none

/-- Path keywords that cannot be used even as raw identifiers. -/
def isForbiddenRawIdent (text : String) : Bool :=
  ["crate", "self", "Self", "super"].contains text

end Silmaril.Languages.Rust.Grammar
