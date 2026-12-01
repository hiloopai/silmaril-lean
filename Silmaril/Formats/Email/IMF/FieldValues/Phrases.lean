module

public import Silmaril.Formats.Email.IMF.FieldValues.Contract

/-! # Phrases and Keywords field bodies (§§3.2.5, 3.6.5, 4.1, 4.5.5) -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

open Surface (raw lex optional cfws obs concat)

inductive PhraseTail where
  | word (token : Lexeme)
  | period
  | space (source : Octets)

def PhraseTail.surface : PhraseTail → Surface
  | .word t => lex .word t
  | .period => raw [46]
  | .space s => cfws s

inductive Phrase where
  | words (first : Lexeme) (rest : List Lexeme)
  | obsolete (first : Lexeme) (rest : List PhraseTail)

def Phrase.surface : Phrase → Surface
  | .words x xs => lex .word x ++ concat (xs.map (lex .word))
  | .obsolete x xs => obs (lex .word x ++ concat (xs.map PhraseTail.surface))

/-- Null slots, including slots consisting solely of CFWS, in `obs-phrase-list`. -/
inductive PhraseSlot where
  | phrase (p : Phrase)
  | empty (space : Option Octets)

def PhraseSlot.surface : PhraseSlot → Surface
  | .phrase p => p.surface
  | .empty s => optional cfws s

def PhraseSlot.phrase? : PhraseSlot → Option Phrase
  | .phrase p => some p
  | .empty _ => none

inductive Keywords where
  | phrases (first : Phrase) (rest : List Phrase)
  | obsolete (first : PhraseSlot) (rest : List PhraseSlot)

def Keywords.surface : Keywords → Surface
  | .phrases p ps => p.surface ++ concat (ps.map fun q => raw [44] ++ q.surface)
  | .obsolete s ss => obs (s.surface ++ concat (ss.map fun q => raw [44] ++ q.surface))

/-- An ordered list of exact phrase slices. Null slots contribute no keyword. -/
def Keywords.phraseBytes (k : Keywords) : List Octets :=
  let ps := match k with
    | .phrases p rest => p :: rest
    | .obsolete s rest => (s :: rest).filterMap PhraseSlot.phrase?
  ps.map fun p => p.surface.bytes

def keywords : Production Keywords (List Octets) := ⟨Keywords.surface, some ∘ Keywords.phraseBytes⟩

end Silmaril.Formats.Email.IMF.FieldValues
