module

public import Silmaril.SSA.FeedbackMeet.Defs

/-! # Backward propagation through label cuts

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Proofs

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
variable {L : LTyR I Γ l} {K : LTyR I Γ j} {B M V D U T : LTyR I Γ k}
    {s : RTm I Γ l (.lab j)} {r : RTm I Γ (.prod j k) (.lab k)}
    {x y : RTm I Γ l (.lab k)}

theorem sub (h : Inside D B) : SubD (B.set .none) (D.set .none) := by
  induction B with
  | top => cases D; exact .top
  | arr => cases D; exact .arr (fun δ => h δ.1 δ.2) (Fx.le_refl _)
  | prod _ _ a b =>
    cases D
    exact .prod (a fun γ z => h γ (.inl z)) (b fun γ z => h γ (.inr z))

theorem inside (h : Reach Sg E K r B M V D) : Inside D B := by
  induction h with
  | left i | right i | frame _ i _ _ | next _ i _ _ | calls _ _ i _ _ _ _ => exact i
  | cover _ _ _ a b =>
    intro γ z
    rw [LTyR.at_meet]
    exact Set.union_subset (a γ z) (b γ z)

private theorem restrict (d : Der Sg E (.eqLab L x y B)) (h : Inside D B) :
    Der Sg E (.eqLab L x y (D.set .none)) :=
  (d.effEqLab rfl (LTyR.set_set ..).symm).subEq (sub h)

variable {b : RTm I Γ (.prod j (.prod k k)) (.lab k)}

/-- Move just the projections into the stoup let. Leave all of b intact. -/
private theorem duplicate (i : Inside U B) (z : Inside T B)
    (a : Der Sg E (.lab .part L s K)) (dx : Der Sg E (.lab .part L x (B.set .none)))
    (d : Der Sg E (.lab .part (K.prod ((U.set .none).prod (T.set .none))) b (D.set .none))) :
    Der Sg E (.eqLab L (round s (split b) x) (.slet (.pair s (.pair x x)) b) (D.set .none)) := by
  let q := Der.pair a dx
  have c : Der Sg E (.lab .part (K.prod (B.set .none)) (split b) (D.set .none)) :=
    .sletLab (.pair (.fst .stoup) (.pair (.subLab (.snd .stoup) (sub i))
      (.subLab (.snd .stoup) (sub z)))) d
  have bow := Der.stoupBetaLab (.sletLab q c)
    (.sletLab (.pair q.fst (.pair (q.snd.subLab (sub i)) (q.snd.subLab (sub z)))) d)
  have back := Der.andBeta2 q.snd dx
  exact bow.transLab ((Der.congPair (.andBeta1 q.fst a)
    (.congPair (back.subEq (sub i)) (back.subEq (sub z)))).congSletLab d.reflLab)

theorem propagate (h : Reach Sg E K r B M V D)
    (ds : Der Sg E (.lab .part L s K))
    (dx : Der Sg E (.lab .part L x (B.set .none))) (dy : Der Sg E (.lab .part L y (B.set .none)))
    (a : Der Sg E (.eqLab L x (round s r x) B)) (c : Der Sg E (.eqLab L y (round s r y) B))
    (d : Der Sg E (.eqLab L x y M)) (e : Der Sg E (.eqLab L x y V)) :
    TypedEquation Sg E L x y D := by
  have pack {J} (i : Inside J B) (eq : Der Sg E (.eqLab L x y J)) :
      TypedEquation Sg E L x y J :=
    ⟨dx.subLab (sub i), dy.subLab (sub i), eq⟩
  have join {J} (i : Inside J B)
      (mid : Der Sg E (.eqLab L (round s r x) (round s r y) (J.set .none))) :
      TypedEquation Sg E L x y J :=
    pack i (((restrict a i).transLab (mid.transLab (restrict c i).symmLab)).effEqLab rfl (LTyR.set_set ..))
  induction h with
  | left i => exact pack i d
  | right i => exact pack i e
  | frame _ i f p => exact pack i (of_framed (dx.subLab (sub i)) (dy.subLab (sub i)) p.equation f)
  | cover _ _ covered p q => exact BaseRecordEquality.meet_covered covered p q
  | next _ i body p =>
    have fb := p.equation.effEqLab rfl (LTyR.set_set _ .none .none).symm
    exact join i ((ds.reflLab.congPair fb).congSletLab body.reflLab)
  | calls g k i eq body p q =>
    apply join i
    rw [eq]
    have f := p.equation.effEqLab rfl (LTyR.set_set _ .none .none).symm
    have t := q.equation.effEqLab rfl (LTyR.set_set _ .none .none).symm
    have cmp := (ds.reflLab.congPair (f.congPair t)).congSletLab body.reflLab
    exact (duplicate (inside g) (inside k) ds dx body).transLab
      (cmp.transLab (duplicate (inside g) (inside k) ds dy body).symmLab)

end SSA.FeedbackMeet.Proofs
