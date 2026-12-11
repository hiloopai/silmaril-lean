module

public import Silmaril.Logic.HOL4.FromLem.Family.Thms

@[expose] public section

/-! # Replace a saturated comparison by HOL4 equality

The shared Lem equation layout contains exactly the occurrences in the
two operands. There is no generated slot for the comparison operator. -/

namespace Silmaril.Logic.HOL4.FromLem.Basic

open Lem Family
variable {F : Core.Fragment} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}
  (V : Vocabulary n) (x y : Core.Term F Γ a)

def layout : Layout n :=
  Layout.allocate V (Lem.ToHOL.Equation.layout x y)

def compareAt : Sentence (layout V x y).sig :=
  let fit := Segment.whole (f := Core.Ref.type) (Lem.ToHOL.refs x ++ Lem.ToHOL.refs y)
  closeGround V.parameters.args Γ fun _ v =>
    .eq (emit (layout V x y) 0 x fit.left v) (emit (layout V x y) _ y fit.right v)

def comparison : family.Assertion F :=
  ⟨n, layout V x y, Lem.ToHOL.Equation.binding x y, compareAt V x y⟩

noncomputable def induced {T : Core.TypeModel} (M : Core.Model F) (δ : Core.TyEnv n) :=
  model (l := layout V x y) (Lem.ToHOL.Equation.binding x y) M δ

end Silmaril.Logic.HOL4.FromLem.Basic
