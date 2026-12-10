module

import Silmaril.Logic.Isabelle.Logics.LCF.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.LCF

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``axioms_ne_bot, ``fol_lt, ``fromFOL, ``derives_iff, ``modelExpansive,
    ``not_iso_full, ``fromFOL_natural, ``fromFOL_not_isIso,
    ``locallySound, ``sat_ufol_iff, ``fragmentIso, ``concreteIso, ``Examples.quoted_FIX,
    ``when_continuous, ``fixedPoint_iff, ``law_sound, ``eval_lower, ``holds_lower, ``holds_iff, ``least_FIX,
    ``subst_lowerTm, ``derives_least_prefixed, ``derives_least_FIX, ``derives_fix_identity,
    ``Examples.when_bit, ``Examples.strict_left, ``Examples.guard_needed, ``Examples.order_induction,
    ``Examples.fix_identity, ``Examples.evens_not_admissible]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.LCF
