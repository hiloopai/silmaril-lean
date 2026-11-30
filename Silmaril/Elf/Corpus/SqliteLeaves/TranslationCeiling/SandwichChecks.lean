module

import Silmaril.Elf.Corpus.SqliteLeaves.Artifact.Defs
import Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Thms
import Silmaril.Semantics.RelationSandwich.Evidence

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.Semantics RelationSandwich

private def proposed : RoundupSource := ⟨⟨7, 0xfffffff8⟩, Entry.memRoundup.request⟩
private def stale : RoundupSource := { proposed with expr := ⟨6, 0xfffffff8⟩ }

private def corpusFunction : FunctionObject :=
  elfFunction .corpusGccO2 .memRoundup Entry.memRoundup.code

private def rejected : SetRel RoundupSource FunctionObject := {(stale, corpusFunction)}

private theorem stale_not_valid : (stale, corpusFunction) ∉ denotationCeiling := by
  rintro ⟨decoded, lift, agree⟩
  have good : liftRoundup corpusFunction = some proposed.expr := by decide +kernel
  rw [good] at lift
  have eq := Option.some.inj lift
  have h := agree 9
  rw [← eq] at h
  exact (by decide : stale.expr.eval 9 ≠ proposed.expr.eval 9) h

private def roundupBounds : RelationSandwich RoundupSource FunctionObject :=
  evidenceEquiv.symm (bodyMatch ⊓ contractMatch, rejected)

/-- The corpus body and contract jointly admit the proposed pair. The stale
proposal still passes the contract check and is explicitly excluded by the
upper bound. The denotation from #5719 lies between these bounds. -/
theorem roundup_sandwich :
    (proposed, corpusFunction) ∈ roundupBounds.lower ∧
      (stale, corpusFunction) ∈ contractMatch ∧
      (stale, corpusFunction) ∉ roundupBounds.upper ∧
      roundupBounds.Compatible denotationCeiling := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, fun h => h rfl, ?_⟩
  refine ⟨inf_le_left.trans bodyMatch_le_denotationCeiling, ?_⟩
  intro p valid excluded
  change p = (stale, corpusFunction) at excluded
  subst p
  exact stale_not_valid valid

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
