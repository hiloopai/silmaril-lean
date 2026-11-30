module

public import Silmaril.Elf.TranslationRecord.Defs
import Silmaril.Proofs.Elf.TranslationRecord.Replay

public section

namespace Silmaril.Elf.TranslationRecord

open Silmaril.Formats.Dasl.TranslationRecord (Decl Semantics)
open Silmaril.X86

theorem pure_relates {d : Decl} {program : PureLeaf.Program} (accepted : PureRelates d program) :
    ∃ decoded, Ext.decodeAll (code d).length (code d) = some decoded ∧ PureLeaf.Relates decoded program.ops :=
  Silmaril.Proofs.Elf.TranslationRecord.pure_relates accepted

theorem body_sound (d : Decl) (target : Target d.kind) (i : Invocation)
    (ready : RuntimeReady i d) (valid : Relates d target) : Observes i d target :=
  Silmaril.Proofs.Elf.TranslationRecord.body_sound d target i ready valid

/-- The selected interpretation uses the fixed sequential machine semantics.
External binding and admission carry through the generic replay theorem. -/
theorem sound {programs invoke model bound required} :
    (semantics programs invoke model bound required).Sound :=
  fun _ d target _ _ _ ready valid => body_sound d target (invoke d) ready valid

end Silmaril.Elf.TranslationRecord
