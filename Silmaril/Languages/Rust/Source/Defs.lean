module

/-!
# Rust source coordinates

The profile selects an admitted fragment of the Rust 2024 edition. Its source
reference is the snapshot shipped with Rust 1.85.0, pinned at
<https://github.com/rust-lang/reference/tree/b05d56e8dfab65ac842b898ccdac5cd61c163556>.
Offsets refer to the original source string even when a later stage drops trivia.
-/

public section

namespace Silmaril.Languages.Rust

/-- The version of the source fragment used by the token and syntax interfaces. -/
inductive Profile where
  | rust2024V1
  deriving DecidableEq, Repr

/-- A half-open interval of UTF-8 byte offsets into one original source string.
Source-produced spans satisfy `startByte ≤ endByte ≤ source.utf8ByteSize` and
endpoints lie at UTF-8 boundaries. EOF diagnostics use an empty interval. -/
structure Span where
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- The frontend stage that reports a diagnostic. -/
inductive Phase where
  | lex
  | group
  | parse
  deriving DecidableEq, Repr

/-- Codes for unsupported syntax, scanner errors, delimiter errors and parse errors. -/
inductive ErrorCode where
  | unsupported
  | invalidLexeme
  | unterminatedComment
  | unexpectedClose
  | mismatchedClose
  | unclosedGroup
  | expected
  | trailingInput
  deriving DecidableEq, Repr

/-- The primary source range and, when relevant, a second range such as the
opener of a mismatched delimiter. Consumers can match on the code and use the
message for display. -/
structure Diagnostic where
  phase : Phase
  code : ErrorCode
  span : Span
  relatedSpan : Option Span
  message : String
  deriving Repr

end Silmaril.Languages.Rust
