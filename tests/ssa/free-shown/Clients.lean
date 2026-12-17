module

import Silmaril.SSA.KrishnaswamiFreeShown.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms

/-! Silmaril clients of Neel Krishnaswami's backward and forward rules at e2a996fe. -/

namespace SSA.Ve2a996fe.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg

/-- The standard backward model hypotheses are unchanged. The three
conclusions refer to the new lazy environment. -/
theorem standardBackward {A Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A Y] [Nominal A Z]
    {E : SSA.Pool.Env A (Heap A) (Std.Fml A) Y} [MulAction (FinPerm A) E.Q]
    {G : Finset A} {fz : Z → Y} (named : E.Named G)
    (equiv : ∀ (π : FinPerm A) z, fz (π • z) = π • fz z)
    (Rs : Z → Part A (Heap A) (Std.Fml A) → Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R Y → Prop)
    (F : E.Q → Prop) (bs : List (A × A)) :
    BackInvOk (Std.modelD16 A).Mt Std.Fml.sem E Heap.dom G Rs F ∧
    BackStepOk (Std.modelD16 A).Mt Std.Fml.sem E fz Heap.dom G Rs F bs ∧
    BackMoveOk (Std.modelD16 A).Mt Std.Fml.sem E fz Heap.dom G Rs F bs := by
  have h := StandardLazyBack.backHyp named equiv
  exact ⟨backInvOk h, backStepOk h, backMoveOk h⟩

universe u

/-- Only the environment and thread cases are left to this caller. The
hypotheses inside each guarded proposition remain in force. -/
theorem movesOfTwo {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W Fml Y Z Zr : Type u}
    [NomSepAlg A W] [Nominal A Fml] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    [Nominal A Y] [Nominal A Z] [Nominal A Zr] {sem : Fml → Set (Part A W Fml)}
    {M : Machine A S W} {E : SSA.Pool.Env A W Fml Y} [MulAction (FinPerm A) E.Q]
    {fz : Z → Y} {own : W → Finset A} {G : Finset A}
    {Rs : Z → Part A W Fml → Tree (thrSigF A Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF A Fml S).R Y} {Jr : Zr → Part A W Fml → Prop}
    (env : FwdMoveEnvOk M sem E fz own G Rs F τz d Jr)
    (thr : FwdMoveThrOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveOk M sem E fz own G Rs F τz d Jr :=
  fwdMoveOk_of env thr (fwdMoveContOk E fz own G Rs F τz d Jr)

end SSA.Ve2a996fe.SC.Pool.Clients
