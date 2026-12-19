module

public import Silmaril.Proofs.SSA.FeedbackMeet.Propagation

/-! # Type the two loops at their joint invariant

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

theorem left (M V : LTyR I Γ k) : Inside M (M.meet V) :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_left

theorem right (M V : LTyR I Γ k) : Inside V (M.meet V) :=
  fun γ x => by rw [LTyR.at_meet]; exact Set.subset_union_right

private theorem erase (M : LTyR I Γ k) : M.seq .none = M.set .none := by
  induction M with
  | top => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b
  | arr A P f =>
    change LTyR.arr A P ⟨f.ro ∧ False, f.det ∧ False, f.nb ∧ False⟩ = LTyR.arr A P .none
    simp only [and_false]
    rfl

private theorem loose {t : RTm I Γ l (.lab k)} {m : Mode}
    (d : Der Sg E (.lab m (L.set .one) t (M.set a))) :
    Der Sg E (.lab m (L.set .none) t (M.set .none)) := by
  simpa only [erase, LTyR.set_set] using d.thenLab .none

theorem rounds (g : Grades Sg E K r v h M X a b c) :
    Rounds Sg E K r v h M X :=
  ⟨(loose g.first).narrowLab (.prod (.set_none K) (.refl _)),
   (loose g.second).narrowLab (.prod (.set_none K) (.refl _)), (loose g.map).forgetLab⟩

theorem invariant (p : Der Sg E (.lab .part (K.prod (M.set .none)) r (M.set .none)))
    (q : Der Sg E (.lab .part (K.prod (V.set .none)) r (V.set .none))) :
    Der Sg E (.lab .part (K.prod ((M.meet V).set .none)) r ((M.meet V).set .none)) := by
  have m := sub (left M V)
  have n := sub (right M V)
  simpa only [BaseRecordEquality.set_none_meet] using
    (p.narrowLab (.prod (.refl K) m)).meet (q.narrowLab (.prod (.refl K) n))

theorem union (p : Rounds Sg E K r v h M X) (q : Rounds Sg E K r v h V Y) :
    Rounds Sg E K r v h (M.meet V) (X.meet Y) := by
  have x := sub (left X Y)
  have y := sub (right X Y)
  constructor
  · exact invariant p.first q.first
  · exact invariant p.second q.second
  · simpa only [BaseRecordEquality.set_none_meet] using
      (p.map.narrowLab x).meet (q.map.narrowLab y)

theorem square (p : Rounds Sg E K r v h M X) (i : Inside M B)
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B)) :
    Der Sg E (.eqLab (K.prod (X.set .none)) (via r h) (.slet v h) (M.set .none)) := by
  have dt : Der Sg E (.lab .part (K.prod (X.set .none)) (via r h) (M.set .none)) :=
    .sletLab (.pair (.fst .stoup) (.sletLab (.snd .stoup) p.map)) p.first
  have du := Der.sletLab p.second p.map
  have eq := (e.effEqLab rfl (LTyR.set_set B .none .none).symm).subEq (sub i)
  exact change_exits (dt.subLab (.set_none _)) (du.subLab (.set_none _)) eq

private theorem id_cut {A : S.CTy} (t : RTm I Γ l A) : t.ssubst .stoup = t := by
  induction t with
  | stoup | top | abort => rfl
  | fst _ a => exact congrArg RTm.fst a
  | snd _ a => exact congrArg RTm.snd a
  | pair _ _ a b => exact congrArg₂ RTm.pair a b
  | lam _ a => exact congrArg RTm.lam a
  | fix _ u a _ => exact congrArg (fun x => RTm.fix x u) a
  | app _ v a => exact congrArg (fun x => RTm.app x v) a
  | let_ v _ a => exact congrArg (RTm.let_ v) a
  | op f v _ a => exact congrArg (RTm.op f v) a
  | letpair v _ a => exact congrArg (RTm.letpair v) a
  | case v _ _ a b => exact congrArg₂ (RTm.case v) a b
  | slet _ u a _ => exact congrArg (fun x => RTm.slet x u) a
  | inhale A P _ a => exact congrArg (RTm.inhale A P) a
  | exhale A P _ a => exact congrArg (RTm.exhale A P) a
  | observe A P _ a => exact congrArg (RTm.observe A P) a
  | new _ a => exact congrArg RTm.new a
  | par u v _ _ _ a => exact congrArg (RTm.par u v) a

theorem wrap {t : RTm I Γ l (.lab k)} (d : Der Sg E (.lab .part L t M)) :
    Der Sg E (.eqLab L (.slet .stoup t) t M) := by
  have rhs : Der Sg E (.lab .part L (t.ssubst .stoup) M) := by rwa [id_cut]
  simpa only [id_cut] using Der.stoupBetaLab (.sletLab .stoup d) rhs

end SSA.FeedbackMeet.Proofs
