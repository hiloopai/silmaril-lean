module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Empty
import Silmaril.Proofs.SSA.FeedbackMeet.Rounds

/-! # Recover recursive entries from the remaining complete handlers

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

/-- Route the first group of entries back inside the residual loop.
Calls in the other group escape to the loop in the parameters. -/
private def wire : RTm I Γ (.prod (.prod j (.prod d z)) (.prod d z)) (.lab (.prod j (.prod d z))) :=
  .pair (.fst (.fst .stoup)) (.pair (.fst (.snd .stoup)) (.snd (.snd (.fst .stoup))))

private theorem route (X : LTyR I Γ d) (Y : LTyR I Γ z) :
    Der Sg E (.lab .part ((K.prod (X.prod U)).prod (P.prod Y)) wire (K.prod (P.prod U))) :=
  .pair (.fst (.fst .stoup)) (.pair (.fst (.snd .stoup)) (.snd (.snd (.fst .stoup))))

private theorem openLoop (ds : Der Sg E (.lab .part L s K))
    (body : Der Sg E (.lab .part (K.prod (P.prod U)) r (P.prod U))) :
    Der Sg E (.eqLab L (.fix s r) (.fix (.pair s (.fix s r)) (.slet wire r)) (P.prod U)) := by
  have id : Der Sg E (.lab .part (K.prod (P.prod U)) .stoup (K.prod (P.prod U))) := .stoup
  have big := Der.sletLab (route P U) body
  have q := Der.pair id id.snd
  have small := Der.sletLab (.pair q.fst.fst (.pair q.snd.fst q.fst.snd.snd)) body
  have first := Der.andBeta1 q.fst id
  have second := Der.andBeta2 q.snd id.snd
  have call := (second.congFst.congPair first.congSnd.congSnd).transLab
    (Der.andEta (.pair id.snd.fst id.snd.snd) id.snd)
  have recover := (first.congFst.congPair call).transLab (Der.andEta (.pair id.fst id.snd) id)
  have undo := (recover.congSletLab body.reflLab).transLab (FeedbackMeet.Proofs.wrap body)
  have nested := Der.fix ds (Der.fix id big)
  have change := (Der.fixDiag nested (.fix ds small)).transLab (ds.reflLab.congFix undo)
  have un := Der.fixBeta nested (Der.fix (.pair ds nested) big)
  exact (change.symmLab.transLab un).transLab ((ds.reflLab.congPair change).congFix big.reflLab)

theorem complete (ds : Der Sg E (.lab .part L s K))
    (p : Der Sg E (.lab .part (K.prod ((P.prod U).set .none)) r ((P.prod U).set .none)))
    (q : Der Sg E (.lab .part (K.prod ((P.prod U).set .none)) v ((P.prod U).set .none)))
    (first : Der Sg E (.eqLab (K.prod ((P.prod U).set .none)) (.fst r) (.fst v) P))
    (rest : Der Sg E (.eqLab L (.snd (.fix s r)) (.snd (.fix s v)) U)) :
    TypedEquation Sg E L (.fix s r) (.fix s v) (P.prod U) := by
  let A := P.set .none
  let B := U.set .none
  let X := empty I Γ d
  let Y := empty I Γ z
  have l : SubD (A.prod B) (X.prod B) := .prod (forget _) (.refl _)
  have t : SubD (A.prod B) (A.prod Y) := .prod (.refl _) (forget _)
  have x := Der.fix ds p
  have y := Der.fix ds q
  have edge := BaseRecordEquality.record_ext ((x.subLab l).subLab (.set_none _))
    ((y.subLab l).subLab (.set_none _)) (silent _ _ _)
    (rest.effEqLab rfl (LTyR.set_set _ .none .none).symm)
  have head := BaseRecordEquality.record_ext ((p.subLab t).subLab (.set_none _))
    ((q.subLab t).subLab (.set_none _))
    (first.effEqLab rfl (LTyR.set_set _ .none .none).symm) (silent _ _ _)
  have w := route (Sg := Sg) (E := E) (K := K) (P := A) (U := B) X Y
  have innerEq := (ds.reflLab.congPair edge).congFix (w.reflLab.congSletLab head)
  have a := (openLoop ds p).subEq t
  have c := (openLoop ds q).subEq t
  have solved := (a.transLab (innerEq.transLab c.symmLab)).congFst.effEqLab rfl (LTyR.set_set P .none .none)
  exact ⟨x, y, BaseRecordEquality.record_ext x y solved rest⟩

end SSA.FeedbackMeet.Cycles.Proofs
