module

public import Silmaril.SSA.HigherEEC.Equations

public section

namespace Silmaril.Proofs.SSA.HigherEEC

open Silmaril.SSA.HigherEEC
open _root_.SSA (Sig)

variable {S : Sig} {K : Constants S} {X : Value S.Base} (p q : Ports S.Base)

theorem twoStep (t : Term K X (.hom p.returns q.returns)) :
    Eqn (Term.twoStep p q t) (.casesC t .linId) := by
  let f := Term.twoStep p q t
  let k : Term K X (.hom (.sum q.returns (.sum p.returns q.returns)) q.returns) :=
    .casesC .linId f
  have h : Eqn f (.seq (.casesC (.seq t (.seq .inrC .inrC)) .inlC) k) :=
    Eqn.iter_unfold (.branch p q) q _
  have r : Eqn (.seq .inrC f) .linId :=
    ((Eqn.seq (.refl _) h).trans (Eqn.seq_assoc _ _ _).symm).trans
      ((Eqn.seq (Eqn.inrC _ _) (.refl k)).trans (Eqn.inlC _ _))
  have tail : Eqn (.seq (.seq .inrC .inrC) k) .linId :=
    (Eqn.seq_assoc _ _ _).trans ((Eqn.seq (.refl _) (Eqn.inrC _ _)).trans r)
  have l : Eqn (.seq .inlC f) t :=
    ((Eqn.seq (.refl _) h).trans (Eqn.seq_assoc _ _ _).symm).trans
      ((Eqn.seq (Eqn.inlC _ _) (.refl k)).trans
        ((Eqn.seq_assoc _ _ _).trans ((Eqn.seq (.refl t) tail).trans (Eqn.seq_id t))))
  exact (Eqn.casesC_eta f).symm.trans (.casesC l r)

theorem twoLabels (t : Term K X (.hom q.labels p.labels)) :
    Eqn (Term.twoLabels p q t) (.pairC t .linId) := by
  let f := Term.twoLabels p q t
  let k : Term K X (.hom q.labels (.prod q.labels (.prod p.labels q.labels))) :=
    .pairC .linId f
  have h : Eqn f (.seq k (.pairC (.seq (.seq .sndC .sndC) t) .fstC)) :=
    Eqn.fix_unfold q (.branch p q) _
  have r : Eqn (.seq f .sndC) .linId :=
    ((Eqn.seq h (.refl _)).trans (Eqn.seq_assoc _ _ _)).trans
      ((Eqn.seq (.refl k) (Eqn.sndC _ _)).trans (Eqn.fstC _ _))
  have tail : Eqn (.seq k (.seq .sndC .sndC)) .linId :=
    (Eqn.seq_assoc _ _ _).symm.trans ((Eqn.seq (Eqn.sndC _ _) (.refl _)).trans r)
  have l : Eqn (.seq f .fstC) t :=
    ((Eqn.seq h (.refl _)).trans (Eqn.seq_assoc _ _ _)).trans
      ((Eqn.seq (.refl k) (Eqn.fstC _ _)).trans
        ((Eqn.seq_assoc _ _ _).symm.trans ((Eqn.seq tail (.refl t)).trans (Eqn.id_seq t))))
  exact (Eqn.pairC_eta f).symm.trans (.pairC l r)

end Silmaril.Proofs.SSA.HigherEEC
