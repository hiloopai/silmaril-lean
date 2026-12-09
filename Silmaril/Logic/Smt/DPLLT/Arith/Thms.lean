module

public import Silmaril.Logic.Smt.DPLLT.Arith.Defs
public import Silmaril.Logic.Smt.DPLLT.Mixed.Defs
public import Silmaril.Logic.Checker.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Arith

/-! # Checked linear integer theory lemmas: soundness

If the rows of a clause's negation are refuted by an accepted `LinArith.Integer` certificate,
the clause holds in every UFLIA model (`checkClause_sound`). A model falsifying the clause
satisfies every literal of the negation, and its leaf values give an integer point satisfying
every row (`trailRows_holds`).
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Arith

open Silmaril.Logic.LinArith (System)

variable {U : Type} {A : Uflia.Signature U}

/-- The conjunction of the negated literals is impossible, so the clause is theory-valid. -/
theorem checkClause_sound {k : LeafKey A} {atoms : AtomMap A} {C : Clause atoms}
    {c : Certificate} (h : checkClause k atoms C c = true) : ValidClause atoms C :=
  Proofs.checkClause_sound h

/-- An accepted certificate proves integer infeasibility of the rows. -/
theorem Certificate.check_sound {rows : System} {c : Certificate} (h : c.check rows = true) :
    ¬ LinArith.Integer.Feasible rows :=
  Proofs.check_sound h

/-- Linear integer lemmas as the theory side of `DPLLT.Mixed`. -/
def checker (k : LeafKey A) :
    SoundChecker Mixed.Lemma.Valid (fun _ : Mixed.Lemma A => Certificate) where
  check q c := checkClause k q.1 q.2 c
  sound h := checkClause_sound h

end Silmaril.Logic.Smt.DPLLT.Arith
