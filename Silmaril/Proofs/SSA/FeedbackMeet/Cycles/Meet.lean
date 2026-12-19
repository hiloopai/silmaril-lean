module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Cut
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Empty
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Factor
import Silmaril.Proofs.SSA.FeedbackMeet.Propagation
import Silmaril.Proofs.SSA.FeedbackMeet.Rounds

/-! # Combine equations with a common recursive component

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
    {d z : S.LTy} {b : RTm I Γ (exits j d z) (.lab d)}
    {u v : RTm I Γ (exits j d z) (.lab z)} {P Q : LTyR I Γ d} {U T : LTyR I Γ z}

theorem component (a : Der Sg E (.lab .part L s K))
    {B M V : LTyR I Γ (.prod d z)} (im : Inside M B) (iv : Inside V B) (i : Inside (focus P z) B)
    (x : Der Sg E (.lab .part (full K B) (.pair b u) (B.set .none)))
    (y : Der Sg E (.lab .part (full K B) (.pair b v) (B.set .none)))
    (body : Der Sg E (.lab .part (inputs K M V (focus P z)) b (P.set .none)))
    (m : Der Sg E (.eqLab L (program s b u) (program s b v) M))
    (n : Der Sg E (.eqLab L (program s b u) (program s b v) V)) :
    TypedEquation Sg E L (program s b u) (program s b v) (focus P z) := by
  let H := inputs K M V (focus P z)
  have p : Der Sg E (.lab .part H (.pair b u) ((focus P z).set .none)) := by
    change Der Sg E (.lab .part _ _ ((P.set .none).prod ((empty I Γ z).set .none)))
    rw [erased]
    exact .pair body (unused H u)
  have q : Der Sg E (.lab .part H (.pair b v) ((focus P z).set .none)) := by
    change Der Sg E (.lab .part _ _ ((P.set .none).prod ((empty I Γ z).set .none)))
    rw [erased]
    exact .pair body (unused H v)
  have e : Der Sg E (.eqLab H (.pair b u) (.pair b v) (focus P z)) :=
    .congPair (body.reflLab.effEqLab rfl (LTyR.set_set ..)) (silent H u v)
  obtain ⟨left, right⟩ := across a x y i im iv ⟨p, q, e⟩ m n
  exact ⟨left.left, right.right, left.equation.transLab right.equation⟩

private theorem rest {x y : RTm I Γ l (.lab (.prod d z))}
    (a : Der Sg E (.lab .part L x ((P.prod U).set .none)))
    (c : Der Sg E (.lab .part L y ((P.prod U).set .none)))
    (e : Der Sg E (.eqLab L x y (P.prod U))) :
    TypedEquation Sg E L (.snd x) (.snd y) U :=
  ⟨a.snd, c.snd, e.congSnd⟩

theorem meet (a : Der Sg E (.lab .part L s K)) (h : BaseRecordEquality.Covered U T)
    (body : Der Sg E (.lab .part (inputs K (P.prod U) (Q.prod T) (focus (P.meet Q) z))
      b ((P.meet Q).set .none)))
    (p : Der Sg E (.lab .part (full K ((P.prod U).meet (Q.prod T))) u ((U.meet T).set .none)))
    (q : Der Sg E (.lab .part (full K ((P.prod U).meet (Q.prod T))) v ((U.meet T).set .none)))
    (m : Der Sg E (.eqLab L (program s b u) (program s b v) (P.prod U)))
    (n : Der Sg E (.eqLab L (program s b u) (program s b v) (Q.prod T))) :
    TypedEquation Sg E L (program s b u) (program s b v) ((P.prod U).meet (Q.prod T)) := by
  let B := (P.prod U).meet (Q.prod T)
  have im : Inside (P.prod U) B := FeedbackMeet.Proofs.left _ _
  have iv : Inside (Q.prod T) B := FeedbackMeet.Proofs.right _ _
  have i : Inside (focus (P.meet Q) z) B := by
    intro γ w
    cases w with
    | inl => exact Set.Subset.rfl
    | inr x =>
      change (empty I Γ z).at γ x ⊆ _
      rw [vacant]
      exact Set.empty_subset _
  have lm := FeedbackMeet.Proofs.sub im
  have lv := FeedbackMeet.Proofs.sub iv
  have wide := body.narrowLab (.prod (.prod (.refl K) (.prod lm lv)) (FeedbackMeet.Proofs.sub i))
  have x := Der.pair wide p
  have y := Der.pair wide q
  have first := component a im iv i x y body m n
  have f := Der.fix a (tying (B := B.set .none) x)
  have g := Der.fix a (tying (B := B.set .none) y)
  have second := BaseRecordEquality.meet_covered h (rest (f.subLab lm) (g.subLab lm) m)
    (rest (f.subLab lv) (g.subLab lv) n)
  exact ⟨f, g, BaseRecordEquality.record_ext f g first.equation.congFst second.equation⟩

end SSA.FeedbackMeet.Cycles.Proofs
