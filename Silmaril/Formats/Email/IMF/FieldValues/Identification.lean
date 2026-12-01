module

public import Silmaril.Formats.Email.IMF.FieldValues.Phrases

/-! # Identification fields (§§3.6.4, 3.6.6, 4.5.4, 4.5.6) -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

open Surface (raw lex optional cfws obs concat)

inductive IdLeft where
  | dotAtom (text : Octets)
  | obsolete (localPart : Lexeme)

def IdLeft.surface : IdLeft → Surface
  | .dotAtom s => lex .dotAtomText ⟨s, s⟩
  | .obsolete t => obs (lex .localPart t)

def IdLeft.content : IdLeft → Octets
  | .dotAtom s => s
  | .obsolete t => t.content

inductive IdRight where
  | dotAtom (text : Octets)
  | literal (text : List Lexeme)
  | obsolete (domain : Lexeme)

def IdRight.surface : IdRight → Surface
  | .dotAtom s => lex .dotAtomText ⟨s, s⟩
  | .literal ts => raw [91] ++ concat (ts.map (lex .dtext)) ++ raw [93]
  | .obsolete t => obs (lex .domain t)

def IdRight.content : IdRight → Octets
  | .dotAtom s => s
  | .literal ts => [91] ++ ts.flatMap (·.content) ++ [93]
  | .obsolete t => t.content

structure MsgId where
  before : Option Octets
  left : IdLeft
  right : IdRight
  after : Option Octets

def MsgId.surface (m : MsgId) : Surface :=
  optional cfws m.before ++ raw [60] ++ m.left.surface ++ raw [64] ++
  m.right.surface ++ raw [62] ++ optional cfws m.after

/-- Interpreted sides, excluding outer brackets and syntactically invisible
CFWS. The address adapter supplies the content of obsolete sides. -/
structure Identifier where
  left : Octets
  right : Octets
  deriving DecidableEq, Repr

def MsgId.identifier (m : MsgId) : Identifier := ⟨m.left.content, m.right.content⟩

def messageId : Production MsgId Identifier := ⟨MsgId.surface, some ∘ MsgId.identifier⟩

inductive ReplyItem where
  | phrase (value : Phrase)
  | id (value : MsgId)

def ReplyItem.surface : ReplyItem → Surface
  | .phrase p => p.surface
  | .id m => m.surface

def ReplyItem.identifier? : ReplyItem → Option Identifier
  | .phrase _ => none
  | .id m => some m.identifier

inductive IdList where
  | ids (first : MsgId) (rest : List MsgId)
  | obsolete (items : List ReplyItem)

def IdList.surface : IdList → Surface
  | .ids m ms => m.surface ++ concat (ms.map MsgId.surface)
  | .obsolete xs => obs (concat (xs.map ReplyItem.surface))

/-- §4.5.4 discards phrases and preserves identifier order and multiplicity. -/
def IdList.identifiers : IdList → List Identifier
  | .ids m ms => (m :: ms).map MsgId.identifier
  | .obsolete xs => xs.filterMap ReplyItem.identifier?

def references : Production IdList (List Identifier) := ⟨IdList.surface, some ∘ IdList.identifiers⟩

end Silmaril.Formats.Email.IMF.FieldValues
