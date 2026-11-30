module

public import Silmaril.Elf.TranslationRecord.Defs
import Silmaril.X86.PureLeaf.Thms
import Silmaril.X86.BufferLeaf.Thms

public section

namespace Silmaril.Proofs.Elf.TranslationRecord

open Silmaril.Elf.TranslationRecord
open Silmaril.Formats.Dasl.TranslationRecord (Decl)
open Silmaril.X86

theorem pure_relates {d : Decl} {program : PureLeaf.Program} (accepted : PureRelates d program) :
    ∃ decoded, Ext.decodeAll (code d).length (code d) = some decoded ∧ PureLeaf.Relates decoded program.ops :=
  PureLeaf.check_relates accepted.2

theorem body_sound (d : Decl) (target : Target d.kind) (i : Invocation)
    (ready : RuntimeReady i d) (valid : Relates d target) : Observes i d target := by
  rcases d with ⟨id, kind, span, profile, bytes, ref⟩
  cases kind
  · exact PureLeaf.check_sound valid.2 ready.1 ready.2
  · have checked : BufferLeaf.check target (code ⟨id, .buffer, span, profile, bytes, ref⟩) = true :=
      beq_iff_eq.mpr valid.2
    exact BufferLeaf.check_sound checked i.initial i.exit ready.2.1 ready.2.2

end Silmaril.Proofs.Elf.TranslationRecord
