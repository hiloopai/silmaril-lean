module

public import Silmaril.SSA.FeedbackMeet.Defs

/-! # Pairs that can recur on one common heap

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

@[expose] public noncomputable section
namespace SSA.FeedbackMeet.Limits

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
open Nom SepAlg
variable {γ : I.env Γ}

/-- Two owned parts at the same label and argument. -/
structure Parts (I : Model N S W) (k : S.LTy) where
  arg : I.lab k
  p : W
  q : W

/-- One record accepts both parts after arbitrary framing. -/
def Parts.accepts (c : Parts I k) (γ : I.env Γ) (U : LTyR I Γ k) : Prop :=
  c.p ∈ (close U).at γ c.arg ∧ c.q ∈ (close U).at γ c.arg

/-- The same run jumps back in both decompositions. The two frames
are unchanged, but the owned parts and the argument may change.
The nominal outcome has a representative with no bound names. -/
def ReturnsTo (r : RTm I Γ (.prod j k) (.lab k)) (γ : I.env Γ) (c d : Parts I k) : Prop :=
  ∃ f g w w', Join c.p f w ∧ Join c.q g w ∧ Join d.p f w' ∧ Join d.q g w' ∧
    I.M.ExitsTo (r.den γ c.arg) w (Res.mk ∅ (.inr d.arg, w'))

/-- Neither side accepts the pair, and a shared back edge can perpetuate
that conflict. Other executions, including immediate exits, are unrestricted. -/
def Persistent (r : RTm I Γ (.prod j k) (.lab k)) (γ : I.env Γ) (M V : LTyR I Γ k)
    (C : Set (Parts I k)) : Prop :=
  ∀ c ∈ C, ¬ c.accepts γ M ∧ ¬ c.accepts γ V ∧ ∃ d ∈ C, ReturnsTo r γ c d

end SSA.FeedbackMeet.Limits
