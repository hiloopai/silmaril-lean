module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Rounds

/-! # Expose recursive exits without assuming termination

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

private def block (b : RTm I Γ (.prod (.prod j (.prod k k)) k) (.lab k)) :
    RTm I Γ (.prod (.prod j k) k) (.lab k) :=
  .slet (.pair (ports.ssubst (.fst .stoup)) (.snd .stoup)) b

theorem tying (d : Der Sg E (.lab .part ((K.prod (B.prod B)).prod B) b B)) :
    Der Sg E (.lab .part (K.prod B) (tie b) B) :=
  .sletLab (.pair (.pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))) (.snd .stoup)) d

private theorem diagonal (d : Der Sg E (.lab .part ((K.prod (B.prod B)).prod B) b B)) :
    Der Sg E (.eqLab (K.prod B) ((block b).ssubst (.pair .stoup (.snd .stoup))) (tie b) B) := by
  have id : Der Sg E (.lab .part (K.prod B) .stoup (K.prod B)) := .stoup
  have q := Der.pair id id.snd
  have first := Der.andBeta1 q.fst id
  have second := Der.andBeta2 q.snd id.snd
  exact ((first.congFst.congPair (first.congSnd.congPair first.congSnd)).congPair second).congSletLab d.reflLab

/-- Duplicate the recursion variable by the diagonal law, then unfold
only the outer loop. Naturality supplies the seed of the inner loop. -/
theorem factor (a : Der Sg E (.lab .part L s K))
    (d : Der Sg E (.lab .part ((K.prod (B.prod B)).prod B) b B)) :
    Der Sg E (.eqLab L (.fix s (tie b)) (inner s (.fix s (tie b)) (.fix s (tie b)) b) B) := by
  have id : Der Sg E (.lab .part (K.prod B) .stoup (K.prod B)) := .stoup
  have big : Der Sg E (.lab .part ((K.prod B).prod B) (block b) B) :=
    .sletLab (.pair (.pair (.fst (.fst .stoup)) (.pair (.snd (.fst .stoup)) (.snd (.fst .stoup))))
      (.snd .stoup)) d
  have q := Der.pair id id.snd
  have small : Der Sg E (.lab .part (K.prod B) ((block b).ssubst (.pair .stoup (.snd .stoup))) B) :=
    .sletLab (.pair (.pair q.fst.fst (.pair q.fst.snd q.fst.snd)) q.snd) d
  have nested := Der.fix a (Der.fix id big)
  have unfoldEq := Der.fixBeta nested (Der.fix (Der.pair a nested) big)
  have change := (Der.fixDiag nested (.fix a small)).transLab (a.reflLab.congFix (diagonal d))
  have expose := (change.symmLab.transLab unfoldEq).transLab ((a.reflLab.congPair change).congFix big.reflLab)
  have loop := Der.fix a (tying d)
  have p := Der.pair a loop
  have seed := Der.pair p.fst (Der.pair p.snd p.snd)
  have nat := Der.fixNat (u := ports) (t := .slet .stoup b) (s := .pair s (.fix s (tie b)))
    (Der.fix seed (.sletLab .stoup d)) (Der.fix p big)
  have back := Der.andBeta2 p.snd loop
  have restore := ((Der.andBeta1 p.fst a).congPair (back.congPair back)).congFix (FeedbackMeet.Proofs.wrap d)
  exact (expose.transLab nat.symmLab).transLab restore

end SSA.FeedbackMeet.Cycles.Proofs
