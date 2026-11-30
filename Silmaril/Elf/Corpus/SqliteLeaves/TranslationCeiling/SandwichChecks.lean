module

import Silmaril.Elf.Corpus.SqliteLeaves.Artifact.Defs
import Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Thms
import Silmaril.Semantics.RelationSandwich.Evidence

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.Semantics RelationSandwich

private def proposed : RoundupSource := ⟨⟨7, 0xfffffff8⟩, Entry.memRoundup.request⟩
private def stale : RoundupSource := { proposed with expr := ⟨6, 0xfffffff8⟩ }
private def unchecked : RoundupSource := { proposed with expr := ⟨15, 0xfffffff8⟩ }

private def corpusFunction : FunctionObject :=
  elfFunction .corpusGccO2 .memRoundup Entry.memRoundup.code

private def rejected : SetRel RoundupSource FunctionObject := {(stale, corpusFunction)}

private theorem not_valid_of_eval_ne {source : RoundupSource}
    (hne : source.expr.eval 9 ≠ proposed.expr.eval 9) :
    (source, corpusFunction) ∉ denotationCeiling := by
  rintro ⟨decoded, lift, agree⟩
  have good : liftRoundup corpusFunction = some proposed.expr := by decide +kernel
  rw [good] at lift
  have eq := Option.some.inj lift
  have h := agree 9
  rw [← eq] at h
  exact hne h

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
  exact not_valid_of_eval_ne (by decide) valid

/-- The two observations give strict refinements of either one-sided bound.
An additional invalid proposal still lies in the upper bound. -/
theorem roundup_spectrum :
    lowerEmbedding roundupBounds.lower < roundupBounds ∧
      upperEmbedding (OrderDual.toDual roundupBounds.upper) < roundupBounds ∧
      roundupBounds < exactly denotationCeiling := by
  obtain ⟨good, _, staleExcluded, compatible⟩ := roundup_sandwich
  have uncheckedAllowed : (unchecked, corpusFunction) ∈ roundupBounds.upper :=
    fun h => (by decide : unchecked.expr.eval 9 ≠ stale.expr.eval 9)
      (congrArg (fun p : RoundupSource × FunctionObject => p.1.expr.eval 9) h)
  exact ⟨lt_of_le_not_ge (lowerEmbedding_le_iff.mpr le_rfl)
      (fun h => staleExcluded (h.2 (Set.mem_univ _))),
    lt_of_le_not_ge (upperEmbedding_le_iff.mpr le_rfl)
      (fun h => Set.notMem_empty _ (h.1 good)),
    lt_of_le_not_ge (compatible_iff_le_exactly.mp compatible)
      (fun h => not_valid_of_eval_ne (by decide) (h.2 uncheckedAllowed))⟩

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
