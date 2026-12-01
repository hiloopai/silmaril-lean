module

public import Silmaril.Formats.Email.IMF.FieldValues.DateTime

/-! # Return-Path and Received field bodies (§§3.6.7, 4.5.7, verified EID 3979) -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

open Surface (raw lex optional cfws obs concat)

inductive Path where
  | address (angleAddr : Lexeme)
  | empty (before inside after : Option Octets)

def Path.surface : Path → Surface
  | .address t => lex .angleAddr t
  | .empty a b c => optional cfws a ++ raw [60] ++ optional cfws b ++ raw [62] ++ optional cfws c

def Path.address? : Path → Option Octets
  | .address t => some t.content
  | .empty .. => none

def returnPath : Production Path (Option Octets) := ⟨Path.surface, some ∘ Path.address?⟩

inductive ReceivedKind where
  | word | angleAddr | addrSpec | domain
  deriving DecidableEq, Repr

def ReceivedKind.terminal : ReceivedKind → Terminal
  | .word => .word | .angleAddr => .angleAddr | .addrSpec => .addrSpec | .domain => .domain

structure ReceivedToken where
  kind : ReceivedKind
  token : Lexeme

def ReceivedToken.surface (t : ReceivedToken) := lex t.kind.terminal t.token

/-- EID 3979: [1*received-token / CFWS]. CFWS alone carries no token. -/
inductive ReceivedTokens where
  | tokens (first : ReceivedToken) (rest : List ReceivedToken)
  | empty (space : Option Octets)

def ReceivedTokens.surface : ReceivedTokens → Surface
  | .tokens t ts => t.surface ++ concat (ts.map ReceivedToken.surface)
  | .empty s => optional cfws s

def ReceivedTokens.items : ReceivedTokens → List (ReceivedKind × Octets)
  | .tokens t ts => (t :: ts).map fun x => (x.kind, x.token.content)
  | .empty _ => []

inductive Received where
  | stamped (tokens : ReceivedTokens) (date : DateTime)
  | obsolete (tokens : ReceivedTokens)

def Received.surface : Received → Surface
  | .stamped ts d => ts.surface ++ raw [59] ++ d.surface
  | .obsolete ts => obs ts.surface

structure ReceivedValue where
  tokens : List (ReceivedKind × Octets)
  timestamp : Option MailDate.DateTime
  deriving DecidableEq, Repr

def Received.interpret? : Received → Option ReceivedValue
  | .stamped ts d => (d.interpret?).map fun v => ⟨ts.items, some v⟩
  | .obsolete ts => some ⟨ts.items, none⟩

def received : Production Received ReceivedValue := ⟨Received.surface, Received.interpret?⟩

end Silmaril.Formats.Email.IMF.FieldValues
