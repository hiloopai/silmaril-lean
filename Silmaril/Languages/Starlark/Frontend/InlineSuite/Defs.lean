module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.InlineSuite

/-- Consume a logical newline but leave EOF for the enclosing parser. -/
def lineTail : List Token → Option (List Token)
  | [] => some []
  | token :: rest =>
    match token.kind with
    | .newline => some rest
    | .eof => some (token :: rest)
    | _ => none

def startsSeparator : List Token → Bool
  | [] => false
  | token :: _ => token.kind == .symbol ";"

inductive Boundary where
  | done (rest : List Token)
  | next (rest : List Token)

/-- Inspect only the suffix returned by the small-statement parser. In
particular, no source splitting is performed within an expression or literal. -/
def boundary : List Token → Except Diagnostic Boundary
  | [] => .ok (.done [])
  | token :: rest =>
    if token.kind = .symbol ";" then
      match lineTail rest with
      | some tail => .ok (.done tail)
      | none => if startsSeparator rest then .error ⟨.unsupported .inlineSuite, token.span⟩
                else .ok (.next rest)
    else
      match lineTail (token :: rest) with
      | some tail => .ok (.done tail)
      | none => .error ⟨.expected "end of line after an inline definition body", token.span⟩

inductive EndsLine : List Token → List Token → Prop where
  | empty : EndsLine [] []
  | newline {token : Token} {rest : List Token} : token.kind = .newline → EndsLine (token :: rest) rest
  | eof {token : Token} {rest : List Token} : token.kind = .eof → EndsLine (token :: rest) (token :: rest)

/-- Independent delimiter rules. A separator can either continue the suite or
terminate it at line end, but cannot introduce an empty segment. -/
inductive Advances : List Token → Except Diagnostic Boundary → Prop where
  | line {input rest} : EndsLine input rest → Advances input (.ok (.done rest))
  | trailing {token rest tail} : token.kind = .symbol ";" → EndsLine rest tail →
      Advances (token :: rest) (.ok (.done tail))
  | more {token next rest} : token.kind = .symbol ";" → next.kind ≠ .symbol ";" →
      (¬ ∃ tail, EndsLine (next :: rest) tail) → Advances (token :: next :: rest) (.ok (.next (next :: rest)))
  | emptySegment {token next rest} : token.kind = .symbol ";" → next.kind = .symbol ";" →
      Advances (token :: next :: rest) (.error ⟨.unsupported .inlineSuite, token.span⟩)
  | expected {token rest} : token.kind ≠ .symbol ";" → (¬ ∃ tail, EndsLine (token :: rest) tail) →
      Advances (token :: rest) (.error ⟨.expected "end of line after an inline definition body", token.span⟩)

/-- Reuse the caller's small-statement parser and cursor. Resuming changes the
remaining tokens only, so layout and separators cannot advance the end span. -/
structure Grammar (Cursor Stmt : Type) where
  small : Cursor → Except Diagnostic (Stmt × Cursor)
  tokens : Cursor → List Token
  resume : Cursor → List Token → Cursor
  point : Cursor → Span

/-- Bounded nonempty logical-line parsing. Fuel counts small statements, not
characters or physical lines. The production caller supplies token-derived fuel. -/
def parse {Cursor Stmt : Type} (g : Grammar Cursor Stmt) :
    Nat → Cursor → Except Diagnostic (List Stmt × Cursor)
  | 0, s => .error ⟨.exhausted, g.point s⟩
  | n + 1, s => do
    let (stmt, reached) ← g.small s
    match ← boundary (g.tokens reached) with
    | .done tail => return ([stmt], g.resume reached tail)
    | .next tail =>
      let (body, rest) ← parse g n (g.resume reached tail)
      return (stmt :: body, rest)

/-- Independent composition of the existing small-statement result with the
delimiter judgment. Each successful step emits the exact statement it received. -/
inductive Parses {Cursor Stmt : Type} (g : Grammar Cursor Stmt) :
    Nat → Cursor → Except Diagnostic (List Stmt × Cursor) → Prop where
  | exhausted {s} : Parses g 0 s (.error ⟨.exhausted, g.point s⟩)
  | smallError {n s error} : g.small s = .error error → Parses g (n + 1) s (.error error)
  | boundaryError {n s stmt reached error} : g.small s = .ok (stmt, reached) →
      Advances (g.tokens reached) (.error error) → Parses g (n + 1) s (.error error)
  | last {n s stmt reached tail} : g.small s = .ok (stmt, reached) →
      Advances (g.tokens reached) (.ok (.done tail)) → Parses g (n + 1) s (.ok ([stmt], g.resume reached tail))
  | cons {n s stmt reached tail body rest} : g.small s = .ok (stmt, reached) →
      Advances (g.tokens reached) (.ok (.next tail)) → Parses g n (g.resume reached tail) (.ok (body, rest)) →
      Parses g (n + 1) s (.ok (stmt :: body, rest))
  | nextError {n s stmt reached tail error} : g.small s = .ok (stmt, reached) →
      Advances (g.tokens reached) (.ok (.next tail)) → Parses g n (g.resume reached tail) (.error error) →
      Parses g (n + 1) s (.error error)

inductive Arm where
  | elifArm | elseArm | none

/-- Peek only at the token returned by the completed suite. An enclosing
outdent or a following statement cannot be skipped to attach a later arm. -/
@[inline] def armAfter (kind : TokenKind) : Arm :=
  if kind = .keyword "elif" then .elifArm
  else if kind = .keyword "else" then .elseArm
  else .none

/-- Arm attachment at the reached cursor, independently of suite layout. -/
inductive Follows : TokenKind → Arm → Prop where
  | elifArm : Follows (.keyword "elif") .elifArm
  | elseArm : Follows (.keyword "else") .elseArm
  | none {kind} : kind ≠ .keyword "elif" → kind ≠ .keyword "else" → Follows kind .none

end Silmaril.Languages.Starlark.Frontend.InlineSuite
