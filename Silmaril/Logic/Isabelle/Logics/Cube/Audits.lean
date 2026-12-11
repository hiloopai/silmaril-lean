module

import Silmaril.Logic.Isabelle.Logics.Cube.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.Cube

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``quote_injective, ``presentation_ne_bot, ``presentation_le_iff,
    ``fragmentIso, ``derives_iff, ``locallySound, ``beta_iff, ``pts_iff, ``pts_source,
    ``witness_iff, ``witness_pts_iff, ``fromPTS, ``fromPTS_expansive, ``expansion_source,
    ``expansion_not_typed, ``identity_L2, ``identity_type_not_base, ``equation_source_iff,
    ``native_sound, ``systemF_iff, ``systemFOmega_iff, ``Examples.no_sort_collapse,
    ``Examples.L2_not_in_LP, ``Examples.identity_in_term_model,
    ``Examples.guarded_countermodel]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.Cube
