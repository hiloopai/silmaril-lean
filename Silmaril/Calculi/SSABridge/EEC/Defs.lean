module

public import Silmaril.Calculi.SSABridge.LabelModel.Thms
public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms
public import Silmaril.SSA.Krishnaswami.Model.Transport.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Thms

/-! # Neel Krishnaswami's relational EEC† model on the two first-order fragments -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Relational.EEC

open SSA.TypeModel
open Isotope Isotope.Morphism.SSAIter

universe u

variable {S : SSA.Sig} (I : SSA.EEC.Interp S relElgot.{u})
  {Γ K : SSA.Ctx S} {ε : SSA.Eff} {A : S.Ty} {L : S.LTy} {P : S.CTy}

/-- Direct and label instructions may denote different relations. -/
noncomputable def direct : SSA.Interp S rel.{u} := I.toD.map relEquivD

noncomputable def labels : SSA.Interp S rel.{u} := I.toL.map relEquivL

/-- Finite native jumps in the typed input environment. -/
def jumps (J : SSA.Interp S rel.{u}) (r : LambdaSSA.Region (Op S))
    (γ : J.ctx Γ) (l : Nat) (v : Value (Atom J)) : Prop :=
  LambdaSSA.Semantics.Region.Eval (step J) (envOfBound (environment J Γ γ)) r () l v ()

/-- Read the return relation at exit zero by matching packed typed values. -/
def graph (J : SSA.Interp S rel.{u}) (Γ : SSA.Ctx S) (A : S.Ty) (r : LambdaSSA.Region (Op S)) :
    J.ctx Γ → Set (J.ty A) :=
  fun γ => {y | jumps J r γ 0 (pack J A y)}

end Silmaril.Calculi.SSABridge.Relational.EEC
