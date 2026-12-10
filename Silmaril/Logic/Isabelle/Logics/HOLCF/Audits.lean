module

import Silmaril.Logic.Isabelle.Logics.HOLCF.Examples
meta import Lean.Util.CollectAxioms

/-! Audit the Lean dependencies of the presentation, proofs and counterexamples. -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``signature_valid, ``axioms, ``inst, ``Law.quote, ``Rule.quote, ``law_valid, ``rule_valid,
      ``ascending_iff, ``cont_iff, ``cfunIso, ``representation_iff, ``Representation.typedefEquiv,
      ``Representation.typedef_abs, ``rule_of_laws, ``domainInterpretation, ``models_iff, ``rules_isIso,
      ``modelEquiv, ``fromNative, ``modelExpansive, ``entails_iff, ``derivable_sound, ``fragmentIso,
      ``factorization, ``native_square, ``fromNative_not_isIso, ``Derivation.betaProof, ``Examples.derives_fixBottom,
      ``Examples.derives_contFixInd, ``Examples.fixId_valid, ``Examples.successor_fix, ``Examples.not_derives_unguardedInd,
      ``Examples.not_derives_monotoneBeta, ``Examples.hol_lt, ``Examples.not_isIso_fromNativeHOL] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Isabelle.Logics.HOLCF
