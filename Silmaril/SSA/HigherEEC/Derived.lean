module

public import Silmaril.SSA.HigherEEC.Equations
import Silmaril.Proofs.SSA.HigherEEC.Derived

/-! # Derived βη and feedback rules, independent of a model -/

public section

namespace Silmaril.SSA.HigherEEC.Eqn

open _root_.SSA (Sig)
variable {S : Sig} {K : Constants S} {X A B : Value S.Base} {P Q : Computation S.Base}

theorem app_lam (f : Term K (.prod X A) B) (a : Term K X A) :
    Eqn (f.lam.app a) (.comp (.pair .id a) f) :=
  comp (.refl _) (unlam_lam f)

/-- The comparison with the native procedure is invertible already in the syntax. -/
theorem from_toPower (f : Term K X (.fn A (.hom P Q))) : Eqn f.toPower.fromPower f :=
  (lam (cur_beta f.unlam)).trans (lam_unlam f)

theorem to_fromPower (f : Term K X (.hom P (.pow A Q))) : Eqn f.fromPower.toPower f :=
  (cur (unlam_lam _)).trans (cur_eta f)

variable (p q : Ports S.Base)

/-- A two-phase loop eliminates the intermediate state, even if the procedure is impure. -/
theorem twoStep (t : Term K X (.hom p.returns q.returns)) :
    Eqn (Term.twoStep p q t) (.casesC t .linId) :=
  Silmaril.Proofs.SSA.HigherEEC.twoStep p q t

theorem twoLabels (t : Term K X (.hom q.labels p.labels)) :
    Eqn (Term.twoLabels p q t) (.pairC t .linId) :=
  Silmaril.Proofs.SSA.HigherEEC.twoLabels p q t

end Silmaril.SSA.HigherEEC.Eqn
