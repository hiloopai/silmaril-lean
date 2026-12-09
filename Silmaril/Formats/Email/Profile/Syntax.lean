module

public import Mathlib.Data.Set.Lattice.Order
public import Silmaril.Formats.Email.Eml.Thms

@[expose] public section

namespace Silmaril.Formats.Email

/-- Semantic acceptance: meet and join are language intersection and union.
They need not be realizable by a single executable parser or `Eml.Profile`. -/
abbrev SyntaxLanguage := Set IMF.FieldValues.Octets

namespace SyntaxLanguage

open IMF

/-- ASCII IMF wire recognition at a fixed originator edition. -/
def imfModern (edition : Message.Edition) : SyntaxLanguage :=
  {s | Message.Accepts Wire.grammar .modern edition s}

def imfReceive (edition : Message.Edition) : SyntaxLanguage :=
  {s | Message.Accepts Wire.grammar .receive edition s}

/-- Whole EML recognition (including recursive MIME) at fixed settings. -/
def eml (q : Eml.Profile) : SyntaxLanguage := {s | ∃ v, Eml.Reads q s v}

def strict (q : Eml.Profile) : SyntaxLanguage := eml { q with transfer := .strict }
def receive (q : Eml.Profile) : SyntaxLanguage := eml { q with transfer := .receive }

theorem imfModern_lt_imfReceive (edition : Message.Edition) :
    imfModern edition < imfReceive edition := Wire.message_language_strict edition

theorem strict_le_receive (q : Eml.Profile) : strict q ≤ receive q :=
  fun _ ⟨v, h⟩ => ⟨v, Eml.strict_reads_receive h⟩

end SyntaxLanguage
end Silmaril.Formats.Email
