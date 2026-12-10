module

import Silmaril.Logic.Isabelle.Logics.ZF.Quotation.Thms
import Silmaril.Logic.Isabelle.Logics.ZF.Reduct.Thms
import Silmaril.Logic.Isabelle.Logics.IFOL.Kripke.Thms
import Silmaril.Logic.Isabelle.Logics.FOL.Comparison.Thms
meta import Lean.Util.CollectAxioms

/-! Check Lean dependencies separately from the Isabelle object axioms. -/

namespace Silmaril.Logic.Isabelle.Logics

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``IFOL.all_ex_eq, ``IFOL.not_ex_all_eq, ``IFOL.locallySound, ``IFOL.axioms_ne_bot,
    ``IFOL.kripkeSound, ``IFOL.not_derives_test, ``IFOL.fol_derives_test, ``IFOL.axioms_lt_fol,
    ``IFOL.modelExpansive, ``FOL.modelExpansive, ``ZF.modelExpansive, ``FOL.axioms_ne_bot, ``ZF.axioms_ne_bot,
    ``FOL.ofUFOL_subst, ``FOL.toUFOL_subst, ``FOL.ofUFOL_injective, ``FOL.seq_to_ofUFOL,
    ``FOL.toUFOL_derives, ``FOL.derives_ofUFOL_iff, ``FOL.nd_pure_iff, ``FOL.sat_expand_nd,
    ``IFOL.inclusion, ``IFOL.fragmentIso, ``IFOL.derives_iff, ``FOL.code, ``FOL.holds_subst,
    ``FOL.roundtrip, ``FOL.ufol_roundtrip, ``FOL.sat_iff, ``FOL.sound, ``FOL.sat_expandUFOL,
    ``FOL.ufolIso, ``FOL.derives_iff, ``FOL.fragmentIso,
    ``ZF.Algebra.not_mem_empty, ``ZF.Algebra.irrefl, ``ZF.Algebra.exists_inf, ``ZF.Algebra.toSetTheory,
    ``ZF.algebra_iff, ``ZF.algebra_iff_all, ``ZF.subst_mem, ``ZF.not_mem_false_image, ``ZF.no_mem_zero,
    ``ZF.native_emptySet, ``ZF.quote_shadow, ``ZF.quote_splice, ``ZF.quote_infinity,
    ``ZF.pure_all_ex, ``ZF.pure_inhabited_infinite, ``ZF.pure_emptySet,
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
