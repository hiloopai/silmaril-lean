module

public import Silmaril.Calculi.SSABridge.Dataflow.Equations
import Silmaril.Proofs.Calculi.SSABridge.Dataflow.Purity

/-! # Deciding the pure-representative hypothesis of uniformity on open state maps -/

public section

namespace Silmaril.Calculi.SSABridge.Dataflow.Plan

open Isotope

variable {P E : Type} (a : Plan P E)

open LetIter.LocallyNameless in
/-- The candidate representative can be any pure positional term. -/
theorem iter_representative_iff :
    (∃ t, Pure false t ∧ AbortEquiv false .nil β (toIter a.source) t B) ↔ a.pure :=
  ⟨fun ⟨_, hp, h⟩ => Proofs.Dataflow.pure_of_iter a hp h, fun h =>
    ⟨_, a.embed_case ▸ Morphism.CaseIter.embed_pure (a.case_pure h), .refl (toIter_typed a.source)⟩⟩

/-- Exact even for the source premise allowing an equation to a pure term. -/
theorem source_representative_iff :
    (∃ v : SSA.Tm (sig P E) .pure Γ A, SSA.Eqv a.source v.up) ↔ a.pure :=
  ⟨fun ⟨v, h⟩ => a.iter_representative_iff.mp
    ⟨toIter v, toIter_pure v, toIter_up v ▸ toIter_eqv h⟩,
    fun h => let ⟨v, hv⟩ := a.source_pure h; ⟨v, hv ▸ .refl _⟩⟩

open LetCase.LocallyNameless in
theorem case_representative_iff :
    (∃ t, Pure false t ∧ AbortEquiv false .nil β a.caseCode t B) ↔ a.pure :=
  ⟨fun ⟨t, hp, h⟩ => a.iter_representative_iff.mp
    ⟨Morphism.CaseIter.embed t, Morphism.CaseIter.embed_pure hp, a.embed_case ▸ h.toLetIter⟩,
    fun h => ⟨_, a.case_pure h, .equiv (.refl a.case_typed)⟩⟩

/-- No restriction on parallel operands in this characterization. -/
theorem par_representative_iff :
    (∃ (t : LetParIter.Tm Empty (Op (sig P E)) 2) (d : Parallel.Derivation (Op (sig P E)) .nil β t B),
      Parallel.Pure false t ∧ LetParIter.Equiv false .nil a.typing d) ↔ a.pure :=
  ⟨fun ⟨_, d, hp, h⟩ => Proofs.Dataflow.pure_of_par a d hp h,
    fun h => ⟨_, _, a.par_pure h, .refl _⟩⟩

end Silmaril.Calculi.SSABridge.Dataflow.Plan
