module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.RawSchema
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.RawAssignment
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.Halting.ZFC.Certificates
open Silmaril.Logic.SetTheory.Inductive

private def nativeAxiomGoal {n : Nat} : AxiomCertificate n → Option (Formula n)
  | .zf _ schema assignment => schema.check.bind fun checked => checked.val.scope assignment.get
  | .choice x => some (ZFC.choice x)

private theorem nativeAxiomGoal_check {n : Nat} (cert : AxiomCertificate n) (goal : Formula n) :
    nativeAxiomGoal cert = some goal ↔ (cert.check goal).isSome = true := by
  cases cert with
  | zf k schema assignment =>
    cases read : schema.check with
    | none => simp [nativeAxiomGoal, AxiomCertificate.check, read]
    | some checked =>
      obtain ⟨named, valid⟩ := checked
      by_cases same : named.scope assignment.get = some goal <;>
        simp [nativeAxiomGoal, AxiomCertificate.check, read, same]
  | choice x =>
    by_cases same : goal = ZFC.choice x
    · subst goal
      simp [nativeAxiomGoal, AxiomCertificate.check]
    · have other := Ne.symm same
      simp [nativeAxiomGoal, AxiomCertificate.check, same, other]

private theorem choiceGoal_encode {n : Nat} (x : Fin n) :
    substCode [x.val] (encodeFormula ZFC.choiceBody) = some (encodeFormula (ZFC.choice x)) := by
  have images : substitutionImages (fun _ : Fin 1 => x) = [x.val] := rfl
  rw [← images]
  exact substCode_decode (decodeFormula_encode ZFC.choiceBody) (fun _ => x)

private theorem zfGoalCode_eq (scope count fields : Nat) :
    ((namedSchemaCode count fields.unpair.1).bind fun named =>
      (decodeRawAssignment scope count fields.unpair.2).bind fun images =>
        (summarizeNamed images named).bind Prod.snd) =
    ((decodeZF scope (count, fields)).bind nativeAxiomGoal).map encodeFormula := by
  rcases payload : Nat.unpair fields with ⟨schema, assignment⟩
  simp only [decodeZF, payload]
  rw [namedSchemaCode_eq, decodeRawAssignment_eq]
  cases decodeSchema count schema with
  | none => simp
  | some s =>
    cases decodeAssignment scope count assignment with
    | none => simp
    | some a =>
      cases checked : s.check with
      | none => simp [nativeAxiomGoal, checked]
      | some result =>
        simp [nativeAxiomGoal, checked, summarizeNamed_eq]

private theorem axiomGoalCode_eq (scope code : Nat) :
    axiomGoalCode scope code = ((decodeAxiom scope code).bind nativeAxiomGoal).map encodeFormula := by
  simp only [axiomGoalCode, decodeAxiom, unpack]
  generalize tagEq : code % 32 = tag
  have within : tag < 32 := tagEq ▸ Nat.mod_lt code (by decide)
  interval_cases tag <;> try rfl
  · exact zfGoalCode_eq scope (code / 32).unpair.1 (code / 32).unpair.2
  · by_cases valid : code / 32 < scope
    · let x : Fin scope := ⟨code / 32, valid⟩
      have chosen := choiceGoal_encode x
      simp [choiceGoalCode, decodeName, valid, nativeAxiomGoal]
      exact chosen
    · simp [choiceGoalCode, decodeName, valid]

theorem checkAxiomCode_eq (n code goal : Nat) :
    checkAxiomCode n code goal =
      (decodeFormula n goal).any (fun p => (decodeAxiom n code).any (fun cert => (cert.check p).isSome)) := by
  rw [checkAxiomCode, axiomGoalCode_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro accepted
    obtain ⟨p, parsed, rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨cert, read, checked⟩ := Option.bind_eq_some_iff.mp parsed
    simp [decodeFormula_encode, read, (nativeAxiomGoal_check cert p).mp checked]
  · intro accepted
    cases goalRead : decodeFormula n goal with
    | none => simp [goalRead] at accepted
    | some p =>
      cases certRead : decodeAxiom n code with
      | none => simp [goalRead, certRead] at accepted
      | some cert =>
        have checked : (cert.check p).isSome = true := by
          simpa [goalRead, certRead] using accepted
        have result := (nativeAxiomGoal_check cert p).mpr checked
        simp [result, encodeFormula_of_decode goalRead]

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
