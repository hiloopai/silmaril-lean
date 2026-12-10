module

import Silmaril.Logic.Isabelle.HOL.Shallow.Examples
import Silmaril.Logic.Lem.ToIsabelle.Examples
import Silmaril.Logic.Lem.ToIsabelle.Parsed.Thms
import Silmaril.Logic.Lem.ToIsabelle.ParsedRelation.Thms
import Silmaril.Logic.Lem.ToIsabelle.Groups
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
    ``Examples.premise_satisfiable, ``Examples.conclusion_refutable, ``Examples.different_points,
    ``encode_native, ``Frame.Fits.represents, ``expansion_reduct, ``ToIsabelle.fromHOL_expansive,
    ``viaHOL_expansive, ``viaHOL_sentence, ``lower_expansive, ``nativePresentation_expansive,
    ``open_names, ``valid_compare, ``viaHOL_iff, ``viaHOL_entails_iff, ``validated_iff,
    ``entails_of_sequent_proof, ``comparison_iff, ``clause_translation, ``recursive_extension,
    ``predicate_value, ``query_iff, ``Examples.parity_unique, ``Examples.parity_exists,
    ``Examples.nominal_nat, ``Examples.multiplication_iff, ``world_extend, ``claim_valid_iff,
    ``claim_of_derives, ``Parsed.certificate, ``Parsed.verified, ``viaHOL_eq_lowerVia,
    ``equation_compare, ``represented_valid, ``represented_equation, ``entails_of_realizable_proof,
    ``check_query_iff, ``check_represented_iff, ``check_valid_iff, ``ParsedRelation.verified]
  for name in checked do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.ToIsabelle
