module

public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.Sublist
public import Init.Data.UInt

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u

abbrev Bytes := List UInt8

/-- The byte strings denoted by each token. Multiple spellings and empty spellings are allowed. -/
abbrev Family (Token : Type u) := Token → Bytes → Prop

variable {Token : Type u}

/-- Pointwise inclusion of token denotations. -/
def Refines (R S : Family Token) : Prop :=
  ∀ ⦃token bytes⦄, R token bytes → S token bytes

def meet (R S : Family Token) : Family Token :=
  fun token bytes => R token bytes ∧ S token bytes

def join (R S : Family Token) : Family Token :=
  fun token bytes => R token bytes ∨ S token bytes

/-- The denotation of a fixed token list, in token order. -/
def lift (R : Family Token) : Family (List Token)
  | [], bytes => bytes = []
  | token :: tokens, bytes =>
    ∃ head tail, R token head ∧ lift R tokens tail ∧ bytes = head ++ tail

/-- A literal encoder's denotation. Refinement from or into this graph expresses
encoder soundness or completeness, respectively. -/
def graph (encode : Token → Bytes) : Family Token :=
  fun token bytes => bytes = encode token

/-- Each token has at least one spelling. -/
def HasSpelling (R : Family Token) : Prop :=
  ∀ token, ∃ bytes, R token bytes

/-- Every admitted spelling uses at least one byte. -/
def Positive (R : Family Token) : Prop :=
  ∀ ⦃token bytes⦄, R token bytes → bytes ≠ []

/-- Consuming a spelling admitted by P from input leaves rest. -/
def Postfix (P : Bytes → Prop) (input rest : Bytes) : Prop :=
  ∃ spelling, P spelling ∧ input = spelling ++ rest

/-- The exact bytes consumed are themselves an admitted prefix of the input. -/
def ConsumedPrefix (P : Bytes → Prop) (input spelling : Bytes) : Prop :=
  P spelling ∧ spelling <+: input

/-- The consumed length must be in bounds, even when taking more bytes would
return the same list. -/
def Count (P : Bytes → Prop) (input : Bytes) (n : Nat) : Prop :=
  n ≤ input.length ∧ P (input.take n)

/-- For a fixed token and input there is at most one admitted postfix. -/
def PrefixCoherent (R : Family Token) : Prop :=
  ∀ ⦃token input left right⦄,
    Postfix (R token) input left → Postfix (R token) input right → left = right

/-- Every successful executable result is an admitted postfix. -/
def Sound (R : Family Token) (consume : Token → Bytes → Option Bytes) : Prop :=
  ∀ ⦃token input rest⦄, consume token input = some rest → Postfix (R token) input rest

/-- The executable returns every admitted postfix (which requires uniqueness). -/
def Complete (R : Family Token) (consume : Token → Bytes → Option Bytes) : Prop :=
  ∀ ⦃token input rest⦄, Postfix (R token) input rest → consume token input = some rest

end Silmaril.Formats.Tokenization
