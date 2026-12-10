module

public import Silmaril.Logic.Isabelle.Logics.IFOL.Kripke.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.IFOL.Kripke.Basic

/-! # A two-world separation of IFOL from FOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.IFOL

open FOL (Formula)

theorem persistent {k} {w v : Bool} (h : w ≤ v) (P : Formula k) :
    forces w P → forces v P :=
  Proofs.Logic.Isabelle.Logics.IFOL.Kripke.persistent h P

theorem kripkeSound : system.LocallySound valid :=
  Proofs.Logic.Isabelle.Logics.IFOL.Kripke.kripkeSound

theorem not_derives_test : ¬ system.derives [] test :=
  Proofs.Logic.Isabelle.Logics.IFOL.Kripke.not_derives_test

theorem fol_derives_test : FOL.system.derives [] test :=
  Proofs.Logic.Isabelle.Logics.IFOL.Kripke.fol_derives_test

theorem axioms_lt_fol : axioms < FOL.axioms := by
  refine lt_of_le_of_ne axioms_le_fol fun e => not_derives_test ((derives_iff [] _).2 ?_)
  rw [e]
  exact (FOL.derives_iff [] _).1 fol_derives_test

end Silmaril.Logic.Isabelle.Logics.IFOL
