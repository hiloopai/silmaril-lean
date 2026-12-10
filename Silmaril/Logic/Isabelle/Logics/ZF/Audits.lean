module

import Silmaril.Logic.Isabelle.Logics.ZF.Examples
import Silmaril.Logic.Isabelle.Logics.IFOL.Thms
meta import Lean.Util.CollectAxioms

/-! Check Lean dependencies separately from the Isabelle object axioms. -/

namespace Silmaril.Logic.Isabelle.Logics

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``IFOL.all_ex_eq, ``IFOL.not_ex_all_eq, ``IFOL.locallySound, ``IFOL.axioms_ne_bot,
    ``IFOL.inclusion, ``IFOL.fragmentIso, ``IFOL.derives_iff, ``FOL.code, ``FOL.holds_subst,
    ``FOL.roundtrip, ``FOL.ufol_roundtrip, ``FOL.sat_iff, ``FOL.sound, ``FOL.sat_expandUFOL,
    ``FOL.ufolIso, ``FOL.derives_iff, ``FOL.fragmentIso,
    ``ZF.algebra_nonempty, ``ZF.bound_lt_symbol, ``ZF.symbol_injective, ``ZF.eval_primReplace,
    ``ZF.holds_uniquePart, ``ZF.holds_functional, ``ZF.holds_replacement, ``ZF.mem_upair, ``ZF.mem_succ,
    ``ZF.locallySound, ``ZF.standard, ``ZF.holds_translate, ``ZF.sat_expand, ``ZF.sat_of_setTheory,
    ``ZF.inclusion, ``ZF.fragmentIso, ``ZF.derives_iff, ``ZF.setTheoryIso, ``ZF.sound,
    ``ZF.fol_lt_axioms, ``ZF.guarded, ``ZF.not_unguarded]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics
