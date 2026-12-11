module

public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Elaboration.Examples.Thms

/-! # Validity of two named assertions in closed linked files -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples

open Elaboration (Examples.sources linkSources)

def Proven (a : Elaboration.SourceDevelopment .hol Elaboration.Examples.sources) : Prop :=
  let d := a.development
  ∃ p q, named d ["B", "p"] = some p ∧ named d ["B", "q"] = some q ∧
    (plain.room (closed d)).Entails ∅ p ∧ (plain.room (closed d)).Entails ∅ q

/-- The importer is listed first. The proof uses the actual definition
of A.x for B.p, then a sorted HOL certificate for B.q. -/
theorem linked_claims : ∃ a, linkSources .hol Elaboration.Examples.sources = .ok a ∧ Proven a := by
  obtain ⟨a, ok, p, q, hp, hq, _, _, _, _, computed⟩ := Elaboration.Examples.verified
  exact ⟨a, ok, assertion p, assertion q, congrArg (Option.map assertion) hp, congrArg (Option.map assertion) hq,
    (closed_valid _ _).mpr fun I => (computed I).1, (closed_valid _ _).mpr fun I => (computed I).2⟩

end Silmaril.Logic.Lem.Development.Examples
