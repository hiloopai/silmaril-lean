module

import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms
meta import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Thms

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

private def schemas : List (SchemaCertificate 4) :=
  [.ext 0 1 2, .rep 0 1 2 3 (.eq 0 0), .sep 0 1 2 (.eq 0 0), .nul 0 1,
    .pow 0 1 2 3, .pair 0 0 1 2, .union 0 1 2 3, .reg 0 1 2, .inf 0 1 2 3]

-- Every schema lowers successfully with this valid one-variable assignment. Pairing
-- uses coincident input names.
#guard schemas.all fun s => (axiomGoalCode 1
  (encodeAxiom (n := 1) (.zf 4 s #v[some 0, some 0, some 0, some 0]))).isSome

private def separationGoal : Formula 1 :=
  .ex (.all (.iff (.mem 0 1) (.conj (.mem 0 2) (.eq 0 0))))

private def separationCode (p : Named.Formula (Fin 3))
    (assignment : Vector (Option (Fin 1)) 3) : Nat :=
  encodeAxiom (.zf 3 (.sep 0 1 2 p) assignment)

#guard checkAxiomCode 1 (separationCode (.eq 0 0) #v[none, none, some 0]) (encodeFormula separationGoal)
#guard !checkAxiomCode 1 (separationCode (.all 1 (.eq 0 0)) #v[none, none, some 0])
  (encodeFormula separationGoal)
#guard !checkAxiomCode 1 (separationCode (.eq 0 0) #v[none, none, none]) (encodeFormula separationGoal)

-- The inner binder shadows the outer binder with the same name.
#guard summarizeNamed [none] (encodeNamed (.all (0 : Fin 1) (.ex 0 (.eq 0 0)))) ==
  some ([0, 0, 0, 0], some (encodeFormula (n := 0) (.all (.ex (.eq 0 0)))))

#guard (decodeRawAssignment 1 3 0).isNone
#guard (decodeRawAssignment 0 1 (Encodable.encode ([some 0] : List (Option Nat)))).isNone
#guard (namedSchemaCode 2 (encodeSchema (.nul (0 : Fin 2) 0))).isNone
#guard (namedSchemaCode 3 (32 * Nat.pair 3 1 + 4)).isNone
#guard checkAxiomCode 0 (encodeAxiom (n := 0) (.zf 2 (.nul 0 1) #v[none, none]))
  (encodeFormula ZF.emptySet)
#guard checkAxiomCode 1 2 (encodeFormula ZFC.choiceBody)
#guard !checkAxiomCode 0 2 (encodeFormula (n := 0) .bot)
#guard !checkAxiomCode 1 2 0

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
