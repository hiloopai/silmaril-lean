module

public import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms

/-!
# Testing one action with a stationary frame

New definitions for Neel Krishnaswami's concurrent SSA §5.8 and L3(a).
See `NOTICES/KrishnaswamiSSA` for the source revision and attribution.
-/

@[expose] public section

universe u

namespace SSA.NonblockingPaths.Op

open Nom SepAlg

/-- One state, frame `g`, no moves. -/
def stationary (A : Type u) {W : Type u} (g : W) : Env A W where
  Q := PUnit
  frame _ := g
  move _ _ _ _ := False

instance {A W : Type u} (g : W) : MulAction (FinPerm A) (stationary A g).Q where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {A W : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- Some step from the whole `w` leaves the frame `g` intact and makes
no name in `F`. `Machine.Step` also checks freshness for the tree and `w`. -/
def EnabledIn (M : Machine A S W) (a : S.Act) (w g : W) (F : Finset A) : Prop :=
  ∃ B b w' h', M.Step (Tree.op a) w B (Tree.ret b) w' ∧ Join h' g w' ∧ Disjoint B F

end SSA.NonblockingPaths.Op
