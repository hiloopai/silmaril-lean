module

public import Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Check
import Silmaril.Logic.ACL2.X86Run.Status.EnvironmentThms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm
open Standard Object X86Run.Status.Environment

theorem not_equation (x : Object) :
    x.logicalNot = eval Source.notFormals Source.not (by decide) (fun _ => x) := by
  change x.logicalNot = (if x = nil then truth else nil)
  by_cases h : x = nil <;> simp [logicalNot, Object.equal, ofBool, h]

theorem assocEqual_equation (key array : Object) :
    assocEqual key array = eval Source.assocEqualFormals Source.assocEqual (by decide) ![key, array] := by
  change assocEqual key array = (if atom array = nil then
    (if key.equal array.car.car = nil then assocEqual key array.cdr else array.car) else nil)
  rw [assocEqual_native]
  cases array <;> simp [atom, consp, ofBool]
  rfl

theorem assocKeyword_equation (key array : Object) :
    assocKeyword key array =
      eval Source.assocKeywordFormals Source.assocKeyword (by decide) ![key, array] := by
  change assocKeyword key array = (if atom array = nil then
    (if key.equal array.car = nil then assocKeyword key array.cdr.cdr else array) else nil)
  cases array with
  | cons first rest =>
    cases rest <;> simp [assocKeyword, atom, consp, ofBool, car, cdr] <;>
      by_cases h : key = first <;> simp [h] <;> rfl
  | _ => rfl

theorem aref1_equation (name array index : Object) :
    aref1 name array index = eval Source.aref1Formals Source.aref1 (by decide) ![name, array, index] := by
  change aref1 name array index = (
    let entry := if (index.equal headerKey).logicalNot = nil then nil else assocEqual index array
    if entry.logicalNot = nil then entry.cdr else arrayDefault name array)
  simp only [aref1, logicalNot, equal_eq_nil, ne_eq]
  by_cases hi : index = headerKey <;> by_cases he : assocEqual index array = nil <;> simp [hi, he]

theorem query_equation (mode opcode : Object) :
    query mode opcode = eval Source.queryFormals Source.query (by decide) ![mode, opcode] := by
  change query mode opcode = (if mode.equal (integer 0) = nil then mode32 opcode else mode64 opcode)
  by_cases h : mode = integer 0 <;> simp [query, h]

private def entriesSatisfy (p : Object → Bool) : Object → Bool
  | .cons entry tail => p entry.car && entriesSatisfy p tail
  | _ => true

private theorem assocEqual_miss (p : Object → Bool) (key : Object) (hk : p key = false)
    (array : Object) (ha : entriesSatisfy p array = true) : assocEqual key array = nil := by
  induction array with
  | cons entry tail _ ih =>
    simp only [entriesSatisfy, Bool.and_eq_true] at ha
    have hne : key ≠ entry.car := by
      intro h
      rw [h, ha.1] at hk
      contradiction
    simp [assocEqual, hne, ih ha.2]
  | _ => rfl

theorem query_of_missing (mode opcode : Object) (h : byteIndex opcode = false) :
    query mode opcode = missingOpcode := by
  have readMissing (name array : Object)
      (hc : array.consp = true) (hh : array.car.car = headerKey)
      (hk : entriesSatisfy byteIndex array.cdr = true)
      (hd : arrayDefault name array = missingOpcode) : aref1 name array opcode = missingOpcode := by
    by_cases hi : opcode = headerKey
    · simp [aref1, hi, hd]
    · have hmiss := assocEqual_miss byteIndex opcode h array.cdr hk
      simp [aref1, hi, assocEqual_native opcode array, hc, hh, hmiss, hd]
  have h64 : mode64 opcode = missingOpcode :=
    readMissing name64 array64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h32 : mode32 opcode = missingOpcode :=
    readMissing name32 array32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases hm : mode = integer 0 <;> simp [query, hm, h64, h32]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.OpcodeModrm
