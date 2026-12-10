module

import Silmaril.Logic.Isabelle.HOL.Shallow.Examples
import Silmaril.Logic.Lem.ToIsabelle.Examples
meta import Lean.Util.CollectAxioms

/-! Transitive Lean axiom checks for the Isabelle/HOL bridge. -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Isabelle.HOL

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let checked := [``Shallow.Quote.valid_iff, ``Shallow.Quote.sound, ``Shallow.holds_close,
    ``Shallow.Examples.eqTrue_valid, ``ty_inj, ``Frame.valid, ``encode, ``frame_map, ``fits,
    ``Frame.Fits.typed, ``Frame.Fits.denote, ``Frame.Fits.eval_iff, ``Frame.Fits.trueprop_iff,
    ``Frame.Fits.equal_application_iff, ``Frame.Fits.valid_equation_iff, ``Frame.instanceModel_map,
    ``comorphism, ``modelExpansive, ``entails_iff, ``value_eq, ``Declaration.equation_iff,
    ``extension_iff, ``decode_extend, ``extend_encode, ``entails_defined_iff, ``holds_of_derives,
    ``entails_of_room, ``entails_of_derives, ``Examples.keep_defined, ``Examples.selected_value,
    ``Examples.selected_valid, ``Examples.agrees, ``Examples.specialize, ``Examples.specialized,
    ``Examples.premise_satisfiable, ``Examples.conclusion_refutable, ``Examples.different_points]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.ToIsabelle
