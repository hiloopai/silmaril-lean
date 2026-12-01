module

public import Silmaril.Formats.JsonDemo.Lexer.Defs

/-! Whole-input RFC 8259 JSON demo with a separate grammar over significant tokens. -/

@[expose] public section

namespace Silmaril.Formats.JsonDemo

inductive Value where
  | null
  | bool (value : Bool)
  | string (value : String)
  /-- The exact validated RFC 8259 number lexeme. -/
  | number (spelling : String)
  | array (items : List Value)
  /-- Members in source order, including duplicate names. -/
  | object (members : List (String × Value))
  deriving BEq, Repr

inductive SyntaxErrorKind where
  | expectedValue
  | expectedArraySeparator
  | expectedObjectKey
  | expectedColon
  | expectedObjectSeparator
  | trailingInput
  | fuelExhausted
  deriving BEq, Repr

structure SyntaxError where
  kind : SyntaxErrorKind
  offset : Nat
  deriving BEq, Repr

inductive Error where
  | lex (error : LexError)
  | syntax (error : SyntaxError)
  deriving BEq, Repr

namespace Internal

def syntaxFail {α : Type} (endOffset : Nat) (tokens : List Token)
    (kind : SyntaxErrorKind) : Except SyntaxError α :=
  .error ⟨kind, (tokens.head?.map Token.offset).getD endOffset⟩

mutual
  def readValue (endOffset : Nat) : Nat → List Token →
      Except SyntaxError (Value × List Token)
    | 0, tokens => syntaxFail endOffset tokens .fuelExhausted
    | fuel + 1, tokens => match tokens with
      | ⟨.null, _⟩ :: rest => .ok (.null, rest)
      | ⟨.bool b, _⟩ :: rest => .ok (.bool b, rest)
      | ⟨.string s, _⟩ :: rest => .ok (.string s, rest)
      | ⟨.number n, _⟩ :: rest => .ok (.number n, rest)
      | ⟨.arrayOpen, _⟩ :: ⟨.arrayClose, _⟩ :: rest => .ok (.array [], rest)
      | ⟨.objectOpen, _⟩ :: ⟨.objectClose, _⟩ :: rest => .ok (.object [], rest)
      | ⟨.arrayOpen, _⟩ :: rest => do
        let (items, rest) ← readItems endOffset fuel rest []
        pure (.array items, rest)
      | ⟨.objectOpen, _⟩ :: rest => do
        let (members, rest) ← readMembers endOffset fuel rest []
        pure (.object members, rest)
      | _ => syntaxFail endOffset tokens .expectedValue

  def readItems (endOffset : Nat) : Nat → List Token → List Value →
      Except SyntaxError (List Value × List Token)
    | 0, tokens, _ => syntaxFail endOffset tokens .fuelExhausted
    | fuel + 1, tokens, items => do
      let (value, rest) ← readValue endOffset fuel tokens
      let items := value :: items
      match rest with
      | ⟨.arrayClose, _⟩ :: rest => pure (items.reverse, rest)
      | ⟨.comma, _⟩ :: rest => readItems endOffset fuel rest items
      | _ => syntaxFail endOffset rest .expectedArraySeparator

  def readMembers (endOffset : Nat) :
      Nat → List Token → List (String × Value) →
      Except SyntaxError (List (String × Value) × List Token)
    | 0, tokens, _ => syntaxFail endOffset tokens .fuelExhausted
    | fuel + 1, tokens, members => do
      let (key, rest) ← match tokens with
        | ⟨.string key, _⟩ :: rest => pure (key, rest)
        | _ => syntaxFail endOffset tokens .expectedObjectKey
      let rest ← match rest with
        | ⟨.colon, _⟩ :: rest => pure rest
        | _ => syntaxFail endOffset rest .expectedColon
      let (value, rest) ← readValue endOffset fuel rest
      let members := (key, value) :: members
      match rest with
      | ⟨.objectClose, _⟩ :: rest => pure (members.reverse, rest)
      | ⟨.comma, _⟩ :: rest => readMembers endOffset fuel rest members
      | _ => syntaxFail endOffset rest .expectedObjectSeparator
end

end Internal

/-- Parse exactly one value from significant tokens. The caller supplies decoded
strings, validated number spellings, and source offsets, as produced by `lex`. -/
def parseTokens (input : Lexed) : Except SyntaxError Value := do
  -- Entering an array item may reach `readValue` with the same remaining tokens.
  let (value, rest) ← Internal.readValue input.endOffset (2 * input.tokens.length + 1) input.tokens
  match rest with
  | [] => pure value
  | _ => Internal.syntaxFail input.endOffset rest .trailingInput

/-- Lex and parse one complete JSON text, including any surrounding whitespace.
Lexical errors take precedence because the lexer scans all input first. -/
def parse (bytes : List UInt8) : Except Error Value := do
  let tokens ← (lex bytes).mapError Error.lex
  (parseTokens tokens).mapError Error.syntax

end Silmaril.Formats.JsonDemo

end
