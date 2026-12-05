module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.SetTheory.Inductive
open Primrec

theorem choiceGoalCode_prim : Primrec₂ choiceGoalCode :=
  (ite (nat_lt.comp snd fst)
    (substCode_prim.comp (list_cons.comp snd (const [])) (const (encodeFormula ZFC.choiceBody)))
    (const none)).to₂

theorem decodeRawAssignment_prim :
    Primrec (fun q : Nat × Nat × Nat => decodeRawAssignment q.1 q.2.1 q.2.2) := by
  have bound : Primrec (fun q : Option Nat × Nat =>
      q.1.all (fun i => decide (i < q.2))) :=
    (option_casesOn fst (const true)
      ((nat_lt.comp snd (snd.comp fst)).decide.to₂)).of_eq fun ⟨v, _⟩ => by
        cases v <;> rfl
  have valid : PrimrecRel (fun (v : Option Nat) (n : Nat) =>
      v.all (fun i => decide (i < n)) = true) :=
    (Primrec.eq.comp bound (const true)).primrecRel
  have accepts : PrimrecPred (fun q : (Nat × Nat × Nat) × List (Option Nat) =>
      q.2.length = q.1.2.1 ∧ ∀ v ∈ q.2, v.all (fun i => decide (i < q.1.1)) = true) :=
    .and (Primrec.eq.comp (list_length.comp snd) (fst.comp (snd.comp fst)))
      ((PrimrecRel.forall_mem_list valid).comp snd (fst.comp fst))
  have checked := ite accepts (option_some.comp snd) (const none)
  refine (option_bind (Primrec.decode.comp (snd.comp snd)) checked.to₂).of_eq fun q => ?_
  unfold decodeRawAssignment
  cases Encodable.decode (α := List (Option Nat)) q.2.2 with
  | none => rfl
  | some xs => simp [Option.filter, List.all_eq_true]

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
