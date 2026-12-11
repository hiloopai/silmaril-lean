module

import Silmaril.Logic.Isabelle.Logics.HOL.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Isabelle.Logics.HOL

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``translate_injective, ``param_not_mem, ``expand_reduct, ``roomIso, ``roomsIso,
      ``fragmentIso, ``fromNative_eq, ``fromNative_not_isIso, ``modelExpansive, ``entails_iff] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Isabelle.Logics.HOL
