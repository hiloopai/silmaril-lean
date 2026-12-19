module

public import Silmaril.Proofs.SSA.FeedbackMeet.Rounds
import Silmaril.SSA.BaseRuleRepair.Simulation.Thms

/-! # Compare loops by their recursive calls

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

/-- Specialize the open square with the entire second loop. Identity
lets make reassociation possible even when an inlined term cannot type. -/
theorem mapped (d : Der Sg E (.lab .part L s K)) (p : Rounds Sg E K r v h B X)
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B)) :
    Der Sg E (.eqLab L (.slet (.fix s v) h) (round s r (.slet (.fix s v) h)) B) := by
  have loop := Der.fix d p.second
  have q := Der.pair d loop
  have dt : Der Sg E (.lab .part (K.prod (X.set .none)) (via r h) (B.set .none)) :=
    .sletLab (.pair (.fst .stoup) (.sletLab (.snd .stoup) p.map)) p.first
  have l := Der.stoupBetaLab (.sletLab q dt) (.sletLab (.pair q.fst (.sletLab q.snd p.map)) p.first)
  have back := (Der.andBeta2 q.snd loop).congSletLab p.map.reflLab
  have proj := ((Der.andBeta1 q.fst d).congPair back).congSletLab p.first.reflLab
  have eq := q.reflLab.congSletLab (square p (fun _ _ _ hw => hw) e)
  have stage := q.reflLab.congSletLab ((wrap p.second).symmLab.congSletLab p.map.reflLab)
  have assoc := Der.stoupBetaLab (.sletLab q (.sletLab (.sletLab .stoup p.second) p.map))
    (.sletLab (.sletLab q p.second) p.map)
  have fold := (unfold_let d p.second).symmLab.congSletLab p.map.reflLab
  have rhs := stage.transLab (assoc.transLab fold)
  exact (rhs.symmLab.transLab (eq.symmLab.transLab (l.transLab proj))).effEqLab rfl (LTyR.set_set ..)

theorem loops (p : Rounds Sg E K r v h B X) (ds : Der Sg E (.lab .part L s K))
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B))
    (m : Der Sg E (.eqLab L (.fix s r) (.slet (.fix s v) h) M))
    (n : Der Sg E (.eqLab L (.fix s r) (.slet (.fix s v) h) V))
    (f : Reach Sg E K r B M V D) :
    TypedEquation Sg E L (.fix s r) (.slet (.fix s v) h) D := by
  have eq := (unfold_let ds p.first).effEqLab rfl (LTyR.set_set B .none .none)
  exact propagate f ds (.fix ds p.first) (.sletLab (.fix ds p.second) p.map) eq (mapped ds p e) m n

end SSA.FeedbackMeet.Proofs
