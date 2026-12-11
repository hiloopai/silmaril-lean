module

import Silmaril.Logic.Isabelle.Logics.Computational.Comparison
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.Computational

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``no_strict_embedding, ``Truth.operational, ``Truth.denotational, ``Truth.result_iff,
    ``Truth.divergence_iff, ``Truth.order_sat_iff, ``Truth.equality_sat_iff, ``Truth.returns_pure,
    ``Truth.loops_no_result]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.Computational
