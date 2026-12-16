module

public import Silmaril.SSA.HigherEEC.Equations
public import Silmaril.SSA.HigherEEC.Interpretation
import Silmaril.Proofs.SSA.HigherEEC.Sound

/-! # Soundness of the higher-order equations in every EEC† model over a closed base -/

public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory
open _root_.SSA (Sig ElgotModel Distributive)
open _root_.SSA.EEC (Interp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)
  {K : Constants S} (e : Environment I K)

/-- No hypotheses on the interpretation of the extra constants. -/
theorem sound {X Y} {f g : Term K X Y} (h : Eqn f g) : eval I e f = eval I e g :=
  Silmaril.Proofs.SSA.HigherEEC.sound I e h

end Silmaril.SSA.HigherEEC
