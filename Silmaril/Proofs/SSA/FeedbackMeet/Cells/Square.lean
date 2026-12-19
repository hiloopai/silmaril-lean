module

public import Silmaril.SSA.FeedbackMeet.Cells.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Types
import Silmaril.SSA.BaseStructure.Standard.Thms

/-! # The two orders of a round and its mediator

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cells.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)

local notation "Wide" => (bank Assn.top Assn.top Assn.top)
local notation "Locs" => (LTyR.arr Loc Assn.top Fx.none : LTyR I [] Slot)
local notation "Bits" => (exits.set Fx.none)
local notation "Z" => (LTyR.prod Bits Wide)

private theorem allGrow : D (.lab .part Locs grow Locs) := by
  have g := (grow_type (A := .top) (B := .top) (fun _ _ _ _ _ _ => trivial)).forgetLab.thenLab .none
  simp only [BaseStructure.Standard.seq_none] at g
  exact g

private theorem allToss : D (.lab .part Bits toss Bits) := by
  have t := coin.forgetLab.thenLab .none
  simp only [BaseStructure.Standard.seq_none] at t
  exact t

/-- Both orders add two cells at the first entry and ask once at each bit entry. -/
theorem square : D (.eqLab Z (via body mediator) (.slet body mediator) both) := by
  have seed : D (.lab .part Z (.fst .stoup) Bits) := .fst .stoup
  have fb : D (.lab .part Z (.snd .stoup) Wide) := .snd .stoup
  have a := Der.sletLab fb.fst.fst allGrow
  have b := Der.sletLab seed allToss
  have c := Der.sletLab fb.snd allToss
  have r : D (.lab .part Z body Wide) := .pair (.pair a b) fb.snd
  have h : D (.lab .part Wide mediator Wide) :=
    .pair (.pair (.sletLab (.fst (.fst .stoup)) allGrow) (.snd (.fst .stoup)))
      (.sletLab (.snd .stoup) allToss)
  have m := Der.pair (.pair a fb.fst.snd) c
  have g := Der.stoupBetaLab (.sletLab fb h) m
  have q := Der.pair seed m
  have f := (seed.reflLab.congPair g).congSletLab r.reflLab
  have t := Der.stoupBetaLab (.sletLab q r)
    (.pair (.pair (.sletLab q.snd.fst.fst allGrow) (.sletLab q.fst allToss)) q.snd.snd)
  have mid := (Der.andBeta2 q.snd m).congFst.transLab (Der.andBeta1 m.fst (.pair a fb.fst.snd))
  have fa := (mid.congFst.transLab (.andBeta1 (.fst (.pair a fb.fst.snd)) a)).congSletLab allGrow.reflLab
  have fb' := (Der.andBeta1 q.fst seed).congSletLab allToss.reflLab
  have fc := (Der.andBeta2 q.snd m).congSnd.transLab (.andBeta2 m.snd c)
  have l := f.transLab (t.transLab ((fa.congPair fb').congPair fc))
  have e := Der.stoupBetaLab (.sletLab r h)
    (.pair (.pair (.sletLab r.fst.fst allGrow) r.fst.snd) (.sletLab r.snd allToss))
  have p := Der.andBeta1 r.fst (.pair a b)
  have ra := (p.congFst.transLab (.andBeta1 (.fst (.pair a b)) a)).congSletLab allGrow.reflLab
  have rb := p.congSnd.transLab (.andBeta2 (.snd (.pair a b)) b)
  have rc := (Der.andBeta2 r.snd fb.snd).congSletLab allToss.reflLab
  have eq := l.transLab (e.transLab ((ra.congPair rb).congPair rc)).symmLab
  have i : SubD Wide (both.set .none) :=
    .prod (.prod (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
      (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  exact (eq.subEq i).effEqLab rfl (LTyR.set_set ..)

end SSA.FeedbackMeet.Cells.Proofs
