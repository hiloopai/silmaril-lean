module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms

/-!
# Specification choice

Neel Krishnaswami, *ssa-v2*, decision 45. See NOTICES/KrishnaswamiSSA.
This is a new Silmaril model of the action and the two programs in the
duplication test. The original signature and machine are unchanged.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom

/-- The two injections of 1 + 1. -/
abbrev Bit := Unit ⊕ Unit

/-- Extend an arbitrary machine signature by one ordinary action. -/
def withFlip (S : ActSig) : ActSig where
  Kind := S.Kind ⊕ Unit
  Arg := Sum.elim S.Arg (fun _ => Unit)
  Ret := Sum.elim S.Ret (fun _ => Bit)

def flip (S : ActSig) : (withFlip S).Act := ⟨.inr (), ()⟩

/-- Lift an executability attribute. The new kind is for specification. -/
def runnable {S : ActSig} (exec : S.Kind → Prop) : (withFlip S).Kind → Prop :=
  Sum.elim exec (fun _ => False)

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

instance withFlip.arg (k : (withFlip S).Kind) : Nominal 𝔸 ((withFlip S).Arg k) :=
  match k with
  | .inl f => inferInstanceAs (Nominal 𝔸 (S.Arg f))
  | .inr _ => Nominal.discrete 𝔸 Unit

instance withFlip.ret (k : (withFlip S).Kind) : Nominal 𝔸 ((withFlip S).Ret k) :=
  match k with
  | .inl f => inferInstanceAs (Nominal 𝔸 (S.Ret f))
  | .inr _ => inferInstanceAs (Nominal 𝔸 Bit)

/-- Either injection, no private name and no state change, in every frame. -/
noncomputable def choiceMachine (M : Machine 𝔸 S W) : Machine 𝔸 (withFlip S) W where
  step
    | ⟨.inl f, v⟩, w => M.step ⟨f, v⟩ w
    | ⟨.inr _, _⟩, w => some (Set.range fun b : Bit => Res.mk ∅ (b, w))

noncomputable def choose (l r : Tree (withFlip S).R X) : Tree (withFlip S).R X :=
  Tree.node (flip S) (Sum.elim (fun _ => l) (fun _ => r))

noncomputable def twice (S : ActSig) : Tree (withFlip S).R (Bit × Bit) :=
  Tree.node (flip S) fun x => Tree.node (flip S) fun y => Tree.ret (x, y)

noncomputable def shared (S : ActSig) : Tree (withFlip S).R (Bit × Bit) :=
  Tree.node (flip S) fun x => Tree.ret (x, x)

/-- The four may-observations of a sequential action tree. -/
inductive Outcome (𝔸 W X : Type) where
  | exit (made : Finset 𝔸) (value : X) (state : W)
  | fault
  | block
  | diverge

def shows [Nominal 𝔸 X] (M : Machine 𝔸 S W) (t : Tree S.R X) (w : W) :
    Outcome 𝔸 W X → Prop
  | .exit B x v => M.Exits t w B x v
  | .fault => M.Faults t w
  | .block => M.Blocked t w
  | .diverge => M.Diverges t w

end SSA.ExecGhost
