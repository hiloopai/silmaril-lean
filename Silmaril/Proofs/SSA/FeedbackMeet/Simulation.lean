module

public import Silmaril.Proofs.SSA.FeedbackMeet.Loops

/-! # Combine simulations with different effect guarantees

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Proofs

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
variable {z : S.LTy} {L : LTyR I Γ l} {K : LTyR I Γ j} {B M V D : LTyR I Γ k}
    {X Y : LTyR I Γ z} {Z : LTyR I Γ (.prod j z)}
    {s : RTm I Γ l (.lab j)} {r : RTm I Γ (.prod j k) (.lab k)}
    {v : RTm I Γ (.prod j z) (.lab z)} {h : RTm I Γ z (.lab k)} {a b c a' b' c' : Fx}

/-- Put identity lets around the left round and the mediator so that
the primitive simulation substitutes only into those lets. -/
theorem simulate (ds : Der Sg E (.lab .part L s K)) (g : Grades Sg E K r v h M X a b c)
    (i : Inside M B) (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B)) :
    TypedEquation Sg E L (.fix s r) (.slet (.fix s v) h) M := by
  have u := rounds g
  have f := Der.fix ds u.first
  have t := Der.sletLab (Der.fix ds u.second) u.map
  have dr : Der Sg E (.lab .part ((K.prod (M.set .none)).set .one) (.slet .stoup r)
      ((M.set .none).set a)) := by
    change Der Sg E (.lab .part ((K.set .one).prod ((M.set .none).set .one)) _ _)
    rw [LTyR.set_set, LTyR.set_set]
    exact Der.sletLab Der.stoup g.first
  have dv : Der Sg E (.lab .part ((K.prod (X.set .none)).set .one) v ((X.set .none).set b)) := by
    change Der Sg E (.lab .part ((K.set .one).prod ((X.set .none).set .one)) _ _)
    rw [LTyR.set_set, LTyR.set_set]
    exact g.second
  have dh : Der Sg E (.lab .tot ((X.set .none).set .one) (.slet .stoup h) ((M.set .none).set c)) := by
    simpa only [LTyR.set_set] using Der.sletLab Der.stoup g.map
  have eq : Der Sg E (.eqLab L (.fix s (.slet .stoup r)) (.slet (.fix s v) h) (M.set .none)) :=
    .fixSim (h := .slet .stoup h) (t := .slet .stoup r) (t' := v)
      g.side dr dv dh (.fix ds (.sletLab .stoup u.first)) t (square u i e)
  have change := ds.reflLab.congFix (wrap u.first).symmLab
  exact ⟨f, t, (change.transLab eq).effEqLab rfl (LTyR.set_set ..)⟩

theorem mixed (ds : Der Sg E (.lab .part L s K))
    (g : Grades Sg E K r v h M X a b c) (g' : Grades Sg E K r v h V Y a' b' c')
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) (M.meet V)))
    (f : Reach Sg E K r (M.meet V) M V (M.meet V)) :
    TypedEquation Sg E L (.fix s r) (.slet (.fix s v) h) (M.meet V) :=
  loops (union (rounds g) (rounds g')) ds e
    (simulate ds g (left M V) e).equation (simulate ds g' (right M V) e).equation f

end SSA.FeedbackMeet.Proofs
