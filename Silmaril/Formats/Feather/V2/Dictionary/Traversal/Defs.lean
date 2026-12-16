module

public import Silmaril.Formats.Feather.V2.Dictionary.Expansion.Defs

/-! Independent evidence for an ordered prefix of a based singleton
dictionary file. The record headers and final dictionary come from opening. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Traversal

open Arrow.Dictionary (Field)
open Arrow.Dictionary.File (BatchError)
open Arrow.Dictionary.Stream (Batch DictionaryValues)
open Updates (Entry)

/-- The indexed result immediately after the last complete batch. -/
def terminal {ε β : Type} : Option ε → Except ε (Option β)
  | none => .ok none
  | some e => .error e

/-- Traverse the original record vector with the same final dictionary at every
ordinal. A refusal consumes no part of the failing batch and requires no
evidence about the remaining record bodies. -/
inductive Replay (ipc : Arrow.Limits) (input : KBytes) (f : Field) (dict : DictionaryValues) :
    List Entry → List Batch → Option BatchError → Prop where
  | done : Replay ipc input f dict [] [] none
  | failed {d m rest cause}
      (body : Expansion.BatchAt ipc input (d.offset + d.metadataLength) f m dict (.error cause)) :
      Replay ipc input f dict ((d, m) :: rest) [] (some ⟨d.offset, cause⟩)
  | more {d m rest batch bs stop}
      (body : Expansion.BatchAt ipc input (d.offset + d.metadataLength) f m dict (.ok batch))
      (tail : Replay ipc input f dict rest bs stop) :
      Replay ipc input f dict ((d, m) :: rest) (batch :: bs) stop

end Silmaril.Formats.Feather.V2.Dictionary.Traversal
