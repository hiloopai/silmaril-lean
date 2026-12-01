module

public import Silmaril.Formats.Email.IMF.Wire.Lexical
public import Silmaril.Formats.Email.IMF.Wire.Framing

/-! # Concrete address witnesses and their ordered, significant readings -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues
open Piece (literal concat optional)

variable {α : Type}

/-- Concrete leaves for the existing phrase and obs-phrase surface. -/
inductive NameToken where
  | word (w : Word)
  | period
  | space (ws : CFWS)

structure DisplayName where
  first : Word
  rest : List NameToken

def Piece.lexeme (p : Piece) : Lexeme := ⟨p.source, p.value⟩

def NameToken.piece (e : Encoding) : NameToken → Piece
  | .word w => wordPiece e w
  | .period => literal [46]
  | .space ws => ws.piece e

def DisplayName.phrase (e : Encoding) (n : DisplayName) : Phrase :=
  let word := fun w => (wordPiece e w).lexeme
  let first := word n.first
  match n.rest.mapM (fun | .word w => some (word w) | _ => none) with
  | some words => .words first words
  | none => .obsolete first (n.rest.map fun
    | .word w => .word (word w)
    | .period => .period
    | .space ws => .space (ws.piece e).source)

/-- A gap is separate from quoted content (which may itself contain SP or
be empty). Only actual runs of inter-token trivia become a single SP. -/
def NameToken.parts (e : Encoding) : NameToken → List (Option Octets)
  | .period => [some [46]]
  | .space _ => [none]
  | .word w => w.before.toList.map (fun _ => none) ++ [some (w.core.piece e).value] ++
      w.after.toList.map (fun _ => none)

def displayOctets (seen gap : Bool) : List (Option Octets) → Octets
  | [] => []
  | none :: rest => displayOctets seen true rest
  | some v :: rest => (if seen && gap then [32] else []) ++ v ++ displayOctets true false rest

def DisplayName.piece (e : Encoding) (n : DisplayName) : Piece :=
  let tokens := NameToken.word n.first :: n.rest
  let surface := (n.phrase e).surface
  let checked := concat (tokens.map (NameToken.piece e))
  ⟨surface.bytes, displayOctets false false (tokens.flatMap (NameToken.parts e)),
    checked.ok, surface.obsolete || checked.obsolete⟩

inductive Mailbox where
  | bare (a : AddrSpec)
  | named (display : Option DisplayName) (a : AngleAddr)

def Mailbox.piece (e : Encoding) : Mailbox → Piece
  | .bare a => a.piece e
  | .named d a => (optional (DisplayName.piece e) d).hide ++ anglePiece e a

inductive Slot (α : Type) where
  | item (a : α)
  | empty (ws : Option CFWS)

/-- §§3.4, 4.4. Even an obsolete list has a first actual element. Each
leading null slot ends in a comma. Each subsequent slot starts with one. -/
structure AddressSeries (α : Type) where
  leading : List (Option CFWS)
  first : α
  rest : List (Slot α)

def nullPrefix (e : Encoding) (slots : List (Option CFWS)) : Piece :=
  concat (slots.map fun ws => optional (CFWS.piece e) ws ++ literal [44])

def AddressSeries.piece (e : Encoding) (f : α → Piece) (xs : AddressSeries α) : Piece :=
  let before := nullPrefix e xs.leading
  { before with obsolete := before.obsolete || !xs.leading.isEmpty } ++ f xs.first ++
    concat (xs.rest.map fun slot => literal [44] ++ match slot with
      | .item a => f a
      | .empty ws => (optional (CFWS.piece e) ws).obs)

def AddressSeries.tailValues (xs : AddressSeries α) : List α :=
  xs.rest.filterMap fun | .item a => some a | .empty _ => none

inductive GroupList where
  | members (xs : AddressSeries Mailbox)
  | space (ws : CFWS)
  | emptySlots (first : Option CFWS) (rest : List (Option CFWS)) (trailing : Option CFWS)

def GroupList.piece (e : Encoding) : GroupList → Piece
  | .members xs => xs.piece e (Mailbox.piece e)
  | .space ws => ws.piece e
  | .emptySlots first rest ws => (nullPrefix e (first :: rest) ++ optional (CFWS.piece e) ws).obs

def GroupList.mailboxes : GroupList → List Mailbox
  | .members xs => xs.first :: xs.tailValues
  | _ => []

inductive Address where
  | mailbox (m : Mailbox)
  | group (name : DisplayName) (members : Option GroupList) (after : Option CFWS)

def Address.piece (e : Encoding) : Address → Piece
  | .mailbox m => m.piece e
  | .group n ms ws => n.piece e ++ literal [58] ++ optional (GroupList.piece e) ms ++
      literal [59] ++ optional (CFWS.piece e) ws

def Address.meaning (e : Encoding) : Address → Message.Address
  | .mailbox m => .mailbox (m.piece e).value
  | .group n ms _ => .group (n.piece e).value
      ((ms.toList.flatMap GroupList.mailboxes).map fun m => (m.piece e).value)

inductive AddressForm where
  | mailbox (m : Mailbox)
  | mailboxList (xs : AddressSeries Mailbox)
  | address (a : Address)
  | addressList (xs : AddressSeries Address)

def AddressForm.piece (e : Encoding) : AddressForm → Piece
  | .mailbox m => m.piece e
  | .mailboxList xs => xs.piece e (Mailbox.piece e)
  | .address a => a.piece e
  | .addressList xs => xs.piece e (Address.piece e)

def AddressForm.meaning (e : Encoding) : AddressForm → Message.AddressReading
  | .mailbox m => .mailbox (m.piece e).value
  | .mailboxList xs => .mailboxList (xs.first.piece e).value
      (xs.tailValues.map fun m => (m.piece e).value)
  | .address a => .address (a.meaning e)
  | .addressList xs => .addressList (xs.first.meaning e) (xs.tailValues.map (Address.meaning e))

/-- The complete address span obeys the header alphabet and continuation-line
rule, including adjacent folds from different words. Physical lengths depend
on the enclosing field name and colon. -/
def address (e : Encoding) (p : Profile) (s : Octets) (a : Message.AddressReading) : Prop :=
  (p = .receive ∨ modernHeaderLines (splitLines s)) ∧
    ∃ w : AddressForm, (w.piece e).valid p ∧ (w.piece e).source = s ∧ w.meaning e = a

end Silmaril.Formats.Email.IMF.Wire
