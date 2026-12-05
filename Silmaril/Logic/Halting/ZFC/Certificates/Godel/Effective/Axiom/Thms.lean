module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.AxiomCodes
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.AxiomEffective
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.RawAssignment
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.RawSchema

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- The numeric filter matches the native assignment decoder, including its length
and scope checks. -/
theorem decodeRawAssignment_eq (scope count code : Nat) :
    decodeRawAssignment scope count code =
      (decodeAssignment scope count code).map (fun images => assignmentImages images.get) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeRawAssignment_eq scope count code

theorem decodeRawAssignment_prim :
    Primrec (fun q : Nat × Nat × Nat => decodeRawAssignment q.1 q.2.1 q.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeRawAssignment_prim

theorem choiceGoalCode_prim : Primrec₂ choiceGoalCode :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.choiceGoalCode_prim

/-- The nine numeric schema branches agree with native decoding and schema checking,
including rejection of malformed codes and failed syntactic side conditions. -/
theorem namedSchemaCode_eq (k code : Nat) :
    namedSchemaCode k code =
      ((decodeSchema k code).bind SchemaCertificate.check).map (fun parsed => encodeNamed parsed.val) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.namedSchemaCode_eq k code

/-- Numeric leaf acceptance agrees with native acceptance on every pair of raw codes. -/
theorem checkAxiomCode_eq (scope code goal : Nat) :
    checkAxiomCode scope code goal =
      (decodeFormula scope goal).any (fun p =>
        (decodeAxiom scope code).any (fun cert => (cert.check p).isSome)) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkAxiomCode_eq scope code goal

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
