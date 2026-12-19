module

public import Silmaril.SSA.FeedbackMeet.Defs
public import Silmaril.SSA.FeedbackMeet.Cycles.Thms
import Silmaril.Proofs.SSA.FeedbackMeet.Simulation

/-! # Binary label meet through recursive calls

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet

open Ref BaseRuleRepair RecordSaturation
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
variable {L : LTyR I Γ l} {K : LTyR I Γ j} {B M V D U T : LTyR I Γ k}
    {s : RTm I Γ l (.lab j)} {r : RTm I Γ (.prod j k) (.lab k)}
    {x y : RTm I Γ l (.lab k)}

/-- Every left input belongs to the meet. -/
theorem Inside.left (M V : LTyR I Γ k) : Inside M (M.meet V) :=
  Proofs.left M V

/-- Every right input belongs to the meet. -/
theorem Inside.right (M V : LTyR I Γ k) : Inside V (M.meet V) :=
  Proofs.right M V

/-- Backward propagation stays within the invariant. -/
theorem Reach.inside (h : Reach Sg E K r B M V D) : Inside D B :=
  Proofs.inside h

/-- Two solutions of the same recursion agree at all finitely reached records.
The premise equations may use arbitrary cuts and all the original rules. -/
theorem Reach.compare (h : Reach Sg E K r B M V D)
    (ds : Der Sg E (.lab .part L s K))
    (dx : Der Sg E (.lab .part L x (B.set .none))) (dy : Der Sg E (.lab .part L y (B.set .none)))
    (a : Der Sg E (.eqLab L x (round s r x) B)) (c : Der Sg E (.eqLab L y (round s r y) B))
    (d : Der Sg E (.eqLab L x y M)) (e : Der Sg E (.eqLab L x y V)) :
    TypedEquation Sg E L x y D :=
  Proofs.propagate h ds dx dy a c d e

variable {z : S.LTy} {X Y : LTyR I Γ z} {Z : LTyR I Γ (.prod j z)}
    {v : RTm I Γ (.prod j z) (.lab z)} {h : RTm I Γ z (.lab k)} {a b c a' b' c' : Fx}

/-- Forget the simulation guarantees and retain the partial typings. -/
theorem Grades.rounds (g : Grades Sg E K r v h M X a b c) :
    Rounds Sg E K r v h M X :=
  Proofs.rounds g

/-- To type an open round on the union it suffices to type it
at each of the two invariants separately. -/
theorem invariant (p : Der Sg E (.lab .part (K.prod (M.set .none)) r (M.set .none)))
    (q : Der Sg E (.lab .part (K.prod (V.set .none)) r (V.set .none))) :
    Der Sg E (.lab .part (K.prod ((M.meet V).set .none)) r ((M.meet V).set .none)) :=
  Proofs.invariant p q

/-- Combine the two invariants without testing the joint grades. -/
theorem Rounds.union (p : Rounds Sg E K r v h M X) (q : Rounds Sg E K r v h V Y) :
    Rounds Sg E K r v h (M.meet V) (X.meet Y) :=
  Proofs.union p q

/-- An open square makes the mapped loop a solution of the first recursion.
The stoup of the square need not be the actual exit contract. -/
theorem Rounds.mapped (d : Der Sg E (.lab .part L s K)) (p : Rounds Sg E K r v h B X)
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B)) :
    Der Sg E (.eqLab L (.slet (.fix s v) h) (round s r (.slet (.fix s v) h)) B) :=
  Proofs.mapped d p e

/-- Use arbitrary equations of the whole loops at M and V. No test on
their proof trees, totality or effects is needed. Take D = M.meet V for §4.11. -/
theorem loops (p : Rounds Sg E K r v h B X) (ds : Der Sg E (.lab .part L s K))
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B))
    (m : Der Sg E (.eqLab L (.fix s r) (.slet (.fix s v) h) M))
    (n : Der Sg E (.eqLab L (.fix s r) (.slet (.fix s v) h) V))
    (f : Reach Sg E K r B M V D) :
    TypedEquation Sg E L (.fix s r) (.slet (.fix s v) h) D :=
  Proofs.loops p ds e m n f

/-- Use the original simulation rule with explicit stoup lets and a
square on any larger input domain. -/
theorem Grades.simulate (ds : Der Sg E (.lab .part L s K)) (g : Grades Sg E K r v h M X a b c)
    (i : Inside M B) (e : Der Sg E (.eqLab Z (via r h) (.slet v h) B)) :
    TypedEquation Sg E L (.fix s r) (.slet (.fix s v) h) M :=
  Proofs.simulate ds g i e

/-- Derive both premises by simulation, then the prescribed binary meet.
A deterministic mediator on one side may alternate with a deterministic
first round and a nonblocking second round on the other. -/
theorem mixed (ds : Der Sg E (.lab .part L s K))
    (g : Grades Sg E K r v h M X a b c) (g' : Grades Sg E K r v h V Y a' b' c')
    (e : Der Sg E (.eqLab Z (via r h) (.slet v h) (M.meet V)))
    (f : Reach Sg E K r (M.meet V) M V (M.meet V)) :
    TypedEquation Sg E L (.fix s r) (.slet (.fix s v) h) (M.meet V) :=
  Proofs.mixed ds g g' e f

end SSA.FeedbackMeet
