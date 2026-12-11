module

import Silmaril.Logic.Isabelle.Logics.CCL.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.CCL

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``axioms_ne_bot, ``fol_lt, ``fromFOL, ``derives_iff, ``modelExpansive,
    ``not_iso_full, ``fromFOL_natural, ``fromFOL_not_isIso,
    ``locallySound, ``sat_ufol_iff, ``fragmentIso, ``concreteIso, ``Examples.quoted_head,
    ``compatible, ``eq_iff, ``PO_iff, ``EQ_iff, ``induct, ``coinduct3, ``gen_iff, ``observational_iff, ``eval_pure_iff,
    ``Eval.object_eq, ``object_trm_iff, ``trm_iff, ``equality_tests_iff, ``order_tests_iff, ``fix_le,
    ``finite_eq, ``finite_po, ``regular_order_iff, ``regular_equality_iff, ``Examples.streams_pure,
    ``Examples.not_bottom_stream, ``Examples.stream_terminates, ``Examples.streams_regular,
    ``Examples.parity_three, ``Examples.recursive_tail, ``Examples.wrong_tail, ``Examples.streams_in_EQ,
    ``Examples.lazy_left, ``Examples.no_bottom_result, ``Examples.po_unfold, ``Examples.monotonicity_needed]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.CCL
