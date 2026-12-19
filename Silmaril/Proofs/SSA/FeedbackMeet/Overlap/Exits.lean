module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Types
import Silmaril.Proofs.SSA.FeedbackMeet.Rounds
import Silmaril.SSA.FeedbackMeet.Cycles.Thms

/-! # Solve the two frontier equations by unfolding

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
local notation "KeyR" => (fun (A : Assn I [Loc]) => LTyR.arr Loc A Fx.none)
local notation "Rest" => (LTyR.prod out out)
local notation "Wide" => (fun (A : Assn I [Loc]) => LTyR.prod (KeyR A) Rest)
local notation "Edge" => (fun i => LTyR.prod (empty I [] Key) (gate i))

private noncomputable def expanded (i : Bool) : RTm I [] Key (.lab Ends) :=
  if i then .pair (.snd (.snd (loop i))) .stoup else .pair .stoup (.fst (.snd (loop i)))

private theorem expand (i : Bool) : D (.eqLab out (.snd (loop i)) (expanded i) Rest) := by
  have seed : D (.lab .part out .stoup out) := .stoup
  have code := splitType i .top
  have lp := loopType i .top
  have q := Der.pair seed lp
  have g := Der.pair (Der.pair q.fst (Der.pair q.snd q.snd)) q.snd
  have un := Der.fixBeta (s := .stoup) (t := step i) lp (.sletLab g code)
  have back := Der.andBeta2 q.snd lp
  have id := Der.andBeta1 q.fst seed
  have c := (((id.congPair (back.congPair back)).congPair back).congSletLab code.reflLab).congSnd
  have p := Der.pair seed (Der.pair lp lp)
  have v := Der.pair p lp
  have tailType := endType i .top
  have shift := Der.stoupBetaLab (.sletLab v (.snd (.sletLab .stoup code))) (Der.snd (.sletLab v code))
  have tailOnly := v.reflLab.congSletLab
    ((FeedbackMeet.Proofs.wrap code).congSnd.transLab (Der.andBeta2 code.snd tailType))
  have lhs := ((un.congSnd.transLab c).transLab shift.symmLab).transLab tailOnly
  have s := (Der.andBeta1 v.fst p).congFst.transLab (Der.andBeta1 p.fst seed)
  have t := (Der.andBeta2 v.snd lp).congSnd
  cases i
  · have β := Der.stoupBetaLab (.sletLab v tailType) (.pair v.fst.fst v.snd.snd.fst)
    exact (lhs.transLab β).transLab (s.congPair t.congFst)
  · have β := Der.stoupBetaLab (.sletLab v tailType) (.pair v.snd.snd.snd v.fst.fst)
    exact (lhs.transLab β).transLab (t.congSnd.congPair s)

theorem frontier : D (.eqLab out (.snd (loop false)) (.snd (loop true)) Rest) := by
  have seed : D (.lab .part out .stoup out) := .stoup
  have l := (loopType false .top).snd
  have r := (loopType true .top).snd
  have a := Der.pair seed l.fst
  have b := Der.pair r.snd seed
  have la := (expand false).congFst.transLab (Der.andBeta1 a.fst seed)
  have rb := (expand true).congSnd.transLab (Der.andBeta2 b.snd seed)
  have lb := ((expand false).congSnd.transLab (Der.andBeta2 a.snd l.fst)).transLab la
  have ra := ((expand true).congFst.transLab (Der.andBeta1 b.fst r.snd)).transLab rb
  exact BaseRecordEquality.record_ext l r (la.transLab ra.symmLab) (lb.transLab rb.symmLab)

theorem subGate (i : Bool) : SubD Rest (gate i) := by
  have sub : SubD out (empty I [] Key) := .arr (fun _ _ h => h.elim) (Fx.le_refl _)
  cases i
  · exact .prod (.refl out) sub
  · exact .prod sub (.refl out)

theorem edge (i : Bool) : D (.eqLab out (loop false) (loop true) (Edge i)) := by
  have sub : SubD (Wide .top) ((Edge i).set .none) :=
    .prod (.arr (fun _ _ h => h.elim) (Fx.le_refl _)) ((subGate i).trans (.set_none _))
  exact BaseRecordEquality.record_ext ((loopType false .top).subLab sub)
    ((loopType true .top).subLab sub) (silent _ _ _) (frontier.subEq (subGate i))

end SSA.FeedbackMeet.Overlap.Proofs
