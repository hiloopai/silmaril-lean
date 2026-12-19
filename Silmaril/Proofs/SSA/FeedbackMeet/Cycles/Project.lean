module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Complete
import Silmaril.Proofs.SSA.FeedbackMeet.Propagation
import Silmaril.Proofs.SSA.FeedbackMeet.Rounds

/-! # Synthesize the cut by projecting the recursive record

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cycles.Proofs

open Ref BaseRuleRepair
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
variable {L : LTyR I Γ l} {K : LTyR I Γ j} {s : RTm I Γ l (.lab j)}
    {d z : S.LTy} {P Q : LTyR I Γ d} {U T : LTyR I Γ z}
    {r v : RTm I Γ (.prod j (.prod d z)) (.lab (.prod d z))}

theorem project (ds : Der Sg E (.lab .part L s K)) (h : BaseRecordEquality.Covered U T)
    {B : LTyR I Γ (.prod d z)} (union : B = (P.prod U).meet (Q.prod T))
    (p : Der Sg E (.lab .part (K.prod (B.set .none)) r (B.set .none)))
    (q : Der Sg E (.lab .part (K.prod (B.set .none)) v (B.set .none)))
    (first : Der Sg E (.eqLab (K.prod (B.set .none)) (.fst r) (.fst v) (P.meet Q)))
    (m : Der Sg E (.eqLab L (.fix s r) (.fix s v) (P.prod U)))
    (n : Der Sg E (.eqLab L (.fix s r) (.fix s v) (Q.prod T))) :
    TypedEquation Sg E L (.fix s r) (.fix s v) ((P.prod U).meet (Q.prod T)) := by
  subst B
  have x := Der.fix ds p
  have y := Der.fix ds q
  have lm := FeedbackMeet.Proofs.sub (FeedbackMeet.Proofs.left (P.prod U) (Q.prod T))
  have lv := FeedbackMeet.Proofs.sub (FeedbackMeet.Proofs.right (P.prod U) (Q.prod T))
  have e := BaseRecordEquality.meet_covered h
    ⟨(x.subLab lm).snd, (y.subLab lm).snd, m.congSnd⟩
    ⟨(x.subLab lv).snd, (y.subLab lv).snd, n.congSnd⟩
  exact complete ds p q first e.equation

variable {f : RTm I Γ (.prod j (.prod d z)) (.lab d)}
    {g t : RTm I Γ (.prod j (.prod d z)) (.lab z)}

theorem shared (ds : Der Sg E (.lab .part L s K)) (h : BaseRecordEquality.Covered U T)
    (a : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) f ((P.meet Q).set .none)))
    (b : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) g ((U.meet T).set .none)))
    (c : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) t ((U.meet T).set .none)))
    (m : Der Sg E (.eqLab L (.fix s (.pair f g)) (.fix s (.pair f t)) (P.prod U)))
    (n : Der Sg E (.eqLab L (.fix s (.pair f g)) (.fix s (.pair f t)) (Q.prod T))) :
    TypedEquation Sg E L (.fix s (.pair f g)) (.fix s (.pair f t)) ((P.prod U).meet (Q.prod T)) := by
  have eq := (Der.andBeta1 (.fst (.pair a b)) a).transLab (Der.andBeta1 (.fst (.pair a c)) a).symmLab
  exact project ds h rfl (.pair a b) (.pair a c) (eq.effEqLab rfl (LTyR.set_set ..)) m n

end SSA.FeedbackMeet.Cycles.Proofs
