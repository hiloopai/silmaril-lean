module

/-! The bounded reads, lookahead, and maximal runs used in the timestamp grammars. -/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp

inductive Grammar (Token : Type) : Type → Type 1 where
  | pure {α : Type} (value : α) : Grammar Token α
  | fail {α : Type} : Grammar Token α
  | peek : Grammar Token (Option Token)
  | token : Grammar Token Token
  | take (count : Nat) : Grammar Token (List Token)
  | span (test : Token → Bool) : Grammar Token (List Token)
  | bind {α β : Type} (first : Grammar Token α) (next : α → Grammar Token β) : Grammar Token β

namespace Grammar

variable {Token : Type}

instance : Monad (Grammar Token) where
  pure := .pure
  bind := .bind

def require (condition : Bool) : Grammar Token Unit :=
  if condition then pure () else .fail

def option {α : Type} (value : Option α) : Grammar Token α :=
  match value with
  | none => .fail
  | some result => pure result

/-- Execute one grammar production, returning the unconsumed input. -/
def run : {α : Type} → Grammar Token α → List Token → Option (α × List Token)
  | _, .pure value, input => some (value, input)
  | _, .fail, _ => none
  | _, .peek, input => some (input.head?, input)
  | _, .token, [] => none
  | _, .token, t :: rest => some (t, rest)
  | _, .take n, input =>
    let chunk := input.take n
    if chunk.length = n then some (chunk, input.drop n) else none
  | _, .span test, input => some (input.takeWhile test, input.dropWhile test)
  | _, .bind first next, input => do
    let (value, rest) ← first.run input
    (next value).run rest

def exact {α : Type} (production : Grammar Token α) (input : List Token) : Option α := do
  let (value, []) ← production.run input | none
  some value

/-- Relational reading of a production as input splits. Each primitive
describes the tokens it owns, with composition sharing a common suffix. -/
inductive Matches : {α : Type} → Grammar Token α → List Token → α → List Token → Prop where
  | pure {α : Type} (value : α) (input : List Token) : Matches (.pure value) input value input
  | peek (input : List Token) : Matches .peek input input.head? input
  | token (t : Token) (rest : List Token) : Matches .token (t :: rest) t rest
  | take {n : Nat} (chunk rest : List Token) (length : chunk.length = n) :
      Matches (.take n) (chunk ++ rest) chunk rest
  | span (test : Token → Bool) (chunk rest : List Token)
      (included : ∀ t ∈ chunk, test t = true)
      (stopped : ∀ t, rest.head? = some t → test t = false) :
      Matches (.span test) (chunk ++ rest) chunk rest
  | bind {α β : Type} {first : Grammar Token α} {next : α → Grammar Token β}
      {input middle rest : List Token} {value : α} {result : β}
      (left : Matches first input value middle) (right : Matches (next value) middle result rest) :
      Matches (.bind first next) input result rest

end Grammar
end Silmaril.Formats.IonTimestamp
