module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
public import Mathlib.Computability.Primrec.List

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel

theorem decodeName_prim :
    Primrec (fun input : Nat × Nat => (decodeName input.1 input.2).map Fin.val) := by
  refine (Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).of_eq fun input => ?_
  by_cases h : input.2 < input.1 <;> simp [decodeName, h]

theorem decodeAssignment_prim (n : Nat) :
    Primrec (fun input : Nat × Nat => (decodeAssignment n input.1 input.2).map Vector.toList) := by
  have checkLength : Primrec₂ (fun (input : Nat × Nat) (xs : List (Option (Fin n))) =>
      if xs.length = input.1 then some xs else none) :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  refine (Primrec.option_bind (Primrec.decode.comp Primrec.snd) checkLength).of_eq fun input => ?_
  cases h : Encodable.decode (α := List (Option (Fin n))) input.2 with
  | none => simp [decodeAssignment, h]
  | some xs =>
    by_cases length : xs.length = input.1 <;> simp [decodeAssignment, h, length]

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
