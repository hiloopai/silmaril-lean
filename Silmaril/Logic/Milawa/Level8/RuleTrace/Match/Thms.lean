module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Match.Defs
import Silmaril.Proofs.Logic.Milawa.Level8.RuleTrace.Match

public section

namespace Silmaril.Milawa.Level8.RuleTrace

theorem submap_iff (small large : Substitution) :
    submap small large = true ↔ Submap small large :=
  Proofs.submap_iff small large

theorem patmatch_iff (initial supplied : Substitution) (pattern target : Term) :
    (∃ result, patmatch initial pattern target = some result ∧ Submap result supplied) ↔
      Submap initial supplied ∧ PatternInstance supplied pattern target :=
  Proofs.patmatch_iff initial supplied pattern target

theorem patternMatches_iff (pattern target : Term) (sigma : Substitution) :
    patternMatches pattern target sigma = true ↔ PatternInstance sigma pattern target :=
  Proofs.patternMatches_iff pattern target sigma

theorem PatternInstance.substitute_eq {sigma : Substitution} {pattern target : Term}
    (matched : PatternInstance sigma pattern target) : pattern.substitute sigma = target :=
  Proofs.substitute_eq pattern matched

end Silmaril.Milawa.Level8.RuleTrace
