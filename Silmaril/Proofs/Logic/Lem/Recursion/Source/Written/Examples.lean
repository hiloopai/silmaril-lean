module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Written.Examples

namespace Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Proofs

private theorem positive_of {fs} (hp : parsed positive = .ok fs) (ha : admits fs = true) :
    HasTrees positive := by
  unfold admits at ha
  cases h : prepare fs with
  | none => rw [h] at ha; cases ha
  | some j =>
    obtain ⟨s, d, p⟩ := j
    simp only [h, Id.run, pure] at ha
    cases hh : Source.check start s .hol 100 d with
    | error => rw [hh] at ha; cases ha
    | ok x =>
      simp only [hh, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
      exact ⟨fs, s, d, p, hp, h, ha.2, x, hh, ha.1.symm ▸ selected x rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
public theorem positive_trees : HasTrees positive := by
  have hp : parsed positive = parsed positive := rfl
  conv at hp => rhs; cbv
  apply positive_of hp
  decide +kernel

end Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Proofs
