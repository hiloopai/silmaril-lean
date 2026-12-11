module

import Silmaril.Logic.Isabelle.Logics.CTT.Examples
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.CTT

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``quote_injective, ``presentation_ne_bot, ``derives_iff, ``fragmentIso,
    ``fromNative_expansive, ``erasure, ``erase_proof, ``shape_sound, ``shapeModel_iff,
    ``sets_sound, ``setModel_iff, ``setFragmentIso, ``no_empty, ``empty_inhabited, ``zero_one,
    ``collapse, ``nat_ne_empty, ``Native.usesBelow, ``Native.satisfaction_iff,
    ``Native.numeral_equality_iff, ``Native.numeral_identity_iff, ``Native.native_zero_ne_one,
    ``Native.toMLTT, ``Native.toMLTT_expansive, ``Native.entails_iff,
    ``Examples.dependent_pair, ``Examples.native_pair, ``Examples.pair_valid,
    ``Examples.recursion, ``Examples.graph_rejects_zero_one, ``Native.no_to_source,
    ``Native.no_from_source, ``Uniform.proves_iff, ``Uniform.locallySound, ``Uniform.proper,
    ``Uniform.no_empty, ``Uniform.fragmentIso, ``Uniform.native_iff,
    ``Uniform.numeral_equality_iff, ``Uniform.numeral_identity_iff, ``Uniform.diagonal]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.CTT
