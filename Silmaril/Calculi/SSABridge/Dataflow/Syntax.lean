module

public import Silmaril.Calculi.SSABridge.Dataflow.Defs
import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Syntax

/-! # The same inputs, signatures and sequential code in the native tiers -/

public section

namespace Silmaril.Calculi.SSABridge.Dataflow.Plan

open Isotope Morphism

variable {P E : Type} (a : Plan P E)

theorem case_typed : LetCase.LocallyNameless.HasType (Op (sig P E)) .nil β a.caseCode B :=
  Proofs.Dataflow.case_typed a

theorem embed_case : CaseIter.embed a.caseCode = toIter a.source := Proofs.Dataflow.embed_case a

theorem source_pure (h : a.pure) : ∃ v : SSA.Tm (sig P E) .pure Γ A, v.up = a.source :=
  Proofs.Dataflow.source_pure a h

theorem case_pure (h : a.pure) : LetCase.LocallyNameless.Pure false a.caseCode := by
  obtain ⟨v, hv⟩ := a.source_pure h
  have e := CaseIter.embed_injective (a.embed_case.trans ((hv ▸ toIter_up v).trans (embed_toCase v).symm))
  exact e.symm ▸ toCase_pure v

theorem par_pure (h : a.pure) : Parallel.Pure false a.parCode := Proofs.Dataflow.par_pure a h

end Silmaril.Calculi.SSABridge.Dataflow.Plan
