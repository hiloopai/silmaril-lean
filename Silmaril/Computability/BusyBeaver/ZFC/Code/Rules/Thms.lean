module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Rules.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCRuleCode

/-! # The explicit rule codes agree with the numeric rule checks

Each agreement holds for every scope, encoded context and raw code.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.RuleCode

open PartrecCode
open Silmaril.Logic.Halting.ZFC.Certificates

/-- Zero exactly on membership, on `pair (encList l) x`. -/
theorem listMem_eval (l : List Nat) (x : Nat) :
    listMem.eval (Nat.pair (encList l) x) = Part.some (if x ∈ l then 0 else 1) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.listMem_eval l x

theorem hypothesis_eval (scope : Nat) (context : List Nat) (goal : Nat) :
    hypothesis.eval (Nat.pair scope (Nat.pair (encList context) goal)) =
      Part.some (if Godel.checkHypothesis scope context goal then 0 else 1) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.hypothesis_eval scope context goal

theorem reflexivity_eval (scope index goal : Nat) :
    reflexivity.eval (Nat.pair scope (Nat.pair index goal)) =
      Part.some (if Godel.checkReflexivity scope index goal then 0 else 1) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.reflexivity_eval scope index goal

theorem allIntro_eval (scope : Nat) (context : List Nat) (goal : Nat) :
    allIntro.eval (Nat.pair scope (Nat.pair (encList context) goal)) =
      Part.some (encOptPremise (Godel.allIntroPremise scope context goal)) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.allIntro_eval scope context goal

theorem allElim_eval (scope body index goal : Nat) :
    allElim.eval (Nat.pair scope (Nat.pair body (Nat.pair index goal))) =
      Part.some (Encodable.encode (Godel.allElimPremise scope body index goal)) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.allElim_eval scope body index goal

theorem exIntro_eval (scope index goal : Nat) :
    exIntro.eval (Nat.pair scope (Nat.pair index goal)) =
      Part.some (Encodable.encode (Godel.exIntroPremise scope index goal)) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.exIntro_eval scope index goal

theorem exElim_eval (scope : Nat) (context : List Nat) (body goal : Nat) :
    exElim.eval (Nat.pair scope (Nat.pair (encList context) (Nat.pair body goal))) =
      Part.some (encOptTriple (Godel.exElimPremises scope context body goal)) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.exElim_eval scope context body goal

theorem eqSub_eval (scope body x y goal : Nat) :
    eqSub.eval (Nat.pair scope (Nat.pair body (Nat.pair x (Nat.pair y goal)))) =
      Part.some (encOptPair (Godel.eqSubPremises scope body x y goal)) :=
  Proofs.Computability.BusyBeaver.ZFC.RuleCode.eqSub_eval scope body x y goal

end Silmaril.Computability.BusyBeaver.ZFC.RuleCode
