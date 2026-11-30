module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.LeafChecks

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

theorem checkHypothesis_prim :
    Primrec (fun input : Nat × List Nat × Nat => checkHypothesis input.1 input.2.1 input.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkHypothesis_prim

theorem checkReflexivity_prim :
    Primrec (fun input : Nat × Nat × Nat => checkReflexivity input.1 input.2.1 input.2.2) :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkReflexivity_prim

/-- On a coded native context and goal, the numeric hypothesis test agrees with the checker. -/
theorem checkHypothesis_eq {n : Nat} (context : List (Formula n)) (goal : Formula n) :
    checkHypothesis n (context.map encodeFormula) (encodeFormula goal) =
      (check .hyp context goal).isSome :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkHypothesis_eq context goal

/-- The numeric reflexivity test both decodes the term index and checks the native rule. -/
theorem checkReflexivity_eq {n : Nat} (context : List (Formula n)) (goal : Formula n)
    (index : Nat) :
    checkReflexivity n index (encodeFormula goal) =
      ((decodeName n index).bind fun t => check (.eqRefl t) context goal).isSome :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.checkReflexivity_eq context goal index

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
