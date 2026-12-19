module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Factor
import Silmaril.Proofs.SSA.FeedbackMeet.Propagation

/-! # A cut using both premise equations inside a loop

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cycles.Proofs

open Ref BaseRuleRepair
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
variable {L : LTyR I Γ l} {K : LTyR I Γ j} {B M V D : LTyR I Γ k}
    {s : RTm I Γ l (.lab j)} {b c : RTm I Γ (.prod (.prod j (.prod k k)) k) (.lab k)}

theorem across (ds : Der Sg E (.lab .part L s K))
    (p : Der Sg E (.lab .part (full K B) b (B.set .none)))
    (q : Der Sg E (.lab .part (full K B) c (B.set .none)))
    (i : Inside D B) (im : Inside M B) (iv : Inside V B)
    (shared : TypedEquation Sg E (inputs K M V D) b c D)
    (m : Der Sg E (.eqLab L (.fix s (tie b)) (.fix s (tie c)) M))
    (n : Der Sg E (.eqLab L (.fix s (tie b)) (.fix s (tie c)) V)) :
    let x := RTm.fix s (tie b)
    let y := RTm.fix s (tie c)
    TypedEquation Sg E L x (inner s x y b) D ∧ TypedEquation Sg E L (inner s x y b) y D := by
  have x := Der.fix ds (tying p)
  have y := Der.fix ds (tying q)
  have sx := x.subLab (FeedbackMeet.Proofs.sub im)
  have sy := y.subLab (FeedbackMeet.Proofs.sub iv)
  have mid := Der.fix (.pair ds (.pair sx sy)) shared.left
  have a := (factor ds p).subEq (FeedbackMeet.Proofs.sub i)
  have c' := (factor ds q).subEq (FeedbackMeet.Proofs.sub i)
  have l := m.effEqLab rfl (LTyR.set_set _ .none .none).symm
  have r := n.effEqLab rfl (LTyR.set_set _ .none .none).symm
  have body := shared.equation.effEqLab rfl (LTyR.set_set _ .none .none).symm
  have e := (ds.reflLab.congPair (sx.reflLab.congPair r)).congFix shared.left.reflLab
  have f := (ds.reflLab.congPair (l.congPair sy.reflLab)).congFix body
  exact ⟨⟨x.subLab (FeedbackMeet.Proofs.sub i), mid, (a.transLab e).effEqLab rfl (LTyR.set_set ..)⟩,
    ⟨mid, y.subLab (FeedbackMeet.Proofs.sub i), (f.transLab c'.symmLab).effEqLab rfl (LTyR.set_set ..)⟩⟩

end SSA.FeedbackMeet.Cycles.Proofs
