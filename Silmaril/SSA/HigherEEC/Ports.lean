module

public import Silmaril.SSA.HigherEEC.TypesThms

/-! # Iteration and feedback at higher-order returner and label types -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory
open _root_.SSA (Sig Model ElgotModel Distributive)

/-- The same tree describes outgoing values, returners and their dual labels.
Each leaf can carry functions. Binary association is explicit. -/
inductive Ports (B : Type)
  | none
  | one : Value B → Ports B
  | branch : Ports B → Ports B → Ports B

namespace Ports

variable {B : Type}

@[reducible] def payload : Ports B → Value B
  | .none => .zero
  | .one a => a
  | .branch p q => .sum p.payload q.payload

@[reducible] def returns : Ports B → Computation B
  | .none => .empty
  | .one a => .F a
  | .branch p q => .sum p.returns q.returns

@[reducible] def labels : Ports B → Computation B
  | .none => .top
  | .one a => .L a
  | .branch p q => .prod p.labels q.labels

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : _root_.SSA.EEC.Interp S N)

def ret : (p : Ports S.Base) → Model.Copow N.toModel N.I (vt I p.payload) (ct I p.returns)
  | .none => Model.Copow.zero _ _
  | .one _ => Model.Copow.free _ _ _
  | .branch p q => (ret p).sum (ret q)

def lab : (p : Ports S.Base) → Model.Copow N.toModel.dual N.R (vt I p.payload) (ct I p.labels)
  | .none => Model.Copow.zero _ _
  | .one _ => Model.Copow.free _ _ _
  | .branch p q => (lab p).sum (lab q)

end Ports
end Silmaril.SSA.HigherEEC
