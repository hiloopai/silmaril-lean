module

public import Silmaril.SSA.HigherEEC.Power

/-!
# EEC† with ordinary value arrows

New extension of Neel Krishnaswami's two type grammars. An arrow can occur
at any depth. A linear hom and a power keep their original sorts.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory MonoidalClosed
open _root_.SSA (Model Distributive Sig)
open scoped _root_.SSA

mutual
inductive Value (B : Type)
  | base : B → Value B
  | unit | zero
  | prod : Value B → Value B → Value B
  | sum : Value B → Value B → Value B
  | hom : Computation B → Computation B → Value B
  | fn : Value B → Value B → Value B
inductive Computation (B : Type)
  | one | ans | top | empty
  | cop : Value B → Computation B → Computation B
  | pow : Value B → Computation B → Computation B
  | prod : Computation B → Computation B → Computation B
  | sum : Computation B → Computation B → Computation B
end

variable {B : Type}

abbrev Computation.F (A : Value B) := Computation.cop A .one
abbrev Computation.L (A : Value B) := Computation.pow A .ans
abbrev Value.U (P : Computation B) := Value.hom .one P

mutual
@[reducible] def ofValue : _root_.SSA.EEC.VTy B → Value B
  | .base b => .base b
  | .unit => .unit
  | .zero => .zero
  | .prod a b => .prod (ofValue a) (ofValue b)
  | .sum a b => .sum (ofValue a) (ofValue b)
  | .lolli p q => .hom (ofComputation p) (ofComputation q)
@[reducible] def ofComputation : _root_.SSA.EEC.CTy B → Computation B
  | .one => .one
  | .ans => .ans
  | .top => .top
  | .empty => .empty
  | .tensor a p => .cop (ofValue a) (ofComputation p)
  | .arr a p => .pow (ofValue a) (ofComputation p)
  | .with_ p q => .prod (ofComputation p) (ofComputation q)
  | .oplus p q => .sum (ofComputation p) (ofComputation q)
end

@[reducible] def context {S : Sig} : _root_.SSA.EEC.Ctx S → Value S.Base
  | [] => .unit
  | a :: Γ => .prod (context Γ) (ofValue a)

@[reducible] def stoup {S : Sig} : _root_.SSA.EEC.Stoup S → Computation S.Base
  | none => .one
  | some p => ofComputation p

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] (M : Model V) (b : B → V)

mutual
@[reducible] def valObj : Value B → V
  | .base x => b x
  | .unit => 𝟙_ V
  | .zero => 𝟘_ V
  | .prod a c => valObj a ⊗ valObj c
  | .sum a c => valObj a ⊕ₒ valObj c
  | .hom p q => M.hom (compObj p) (compObj q)
  | .fn a c => (ihom (valObj a)).obj (valObj c)
@[reducible] def compObj : Computation B → M.Obj
  | .one => M.I
  | .ans => M.R
  | .top => M.top
  | .empty => M.empty
  | .cop a p => M.cop (valObj a) (compObj p)
  | .pow a p => M.pow (valObj a) (compObj p)
  | .prod p q => M.prod (compObj p) (compObj q)
  | .sum p q => M.coprod (compObj p) (compObj q)
end

end Silmaril.SSA.HigherEEC
