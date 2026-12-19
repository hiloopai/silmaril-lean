module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Types
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Join
import Silmaril.Proofs.SSA.FeedbackMeet.Rounds
import Silmaril.SSA.FeedbackMeet.Cycles.Thms

/-! # Recover the meet by projecting the open rounds

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
local notation "A₀" => (RecordBasis.Example.cell 0)
local notation "A₁" => (RecordBasis.Example.cell 1)
local notation "KeyR" => (fun (A : Assn I [Loc]) => LTyR.arr Loc A Fx.none)
local notation "Rest" => (LTyR.prod out out)
local notation "Wide" => (fun (A : Assn I [Loc]) => LTyR.prod (KeyR A) Rest)

private theorem roundType (i : Bool) (P : Assn I [Loc]) :
    D (.lab .part (out.prod (Wide P)) (step i) (Wide P)) :=
  Cycles.tying (splitType i P)

private theorem common (i : Bool) (P : Assn I [Loc]) :
    D (.eqLab (out.prod (Wide P)) (.fst (step i)) (.slet (.pair ports (.snd .stoup)) recur) (KeyR P)) := by
  have q : D (.lab .part (out.prod (Wide P)) (.pair ports (.snd .stoup)) (full out (Wide P))) :=
    .pair (.pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))) (.snd .stoup)
  have t := splitType i P
  have a : D (.lab .part (full out (Wide P)) recur (KeyR P)) := by
    apply head (.fst (.snd .stoup))
    rintro (_ | _)
    · exact .fst (.snd (.fst (.snd (.fst .stoup))))
    · exact .snd (.snd (.snd (.snd (.fst .stoup))))
  have shift := Der.stoupBetaLab (.sletLab q (.fst (.sletLab .stoup t))) (.fst (.sletLab q t))
  have first := (FeedbackMeet.Proofs.wrap t).congFst.transLab (.andBeta1 t.fst a)
  exact shift.symmLab.transLab (q.reflLab.congSletLab first)

theorem projected (φ ψ : Fx) :
    D (.eqLab out (loop false) (loop true) ((record false φ).meet (record true ψ))) := by
  let B := (record false φ).meet (record true ψ)
  let P := Assn.or A₀ A₁
  have eq : B.set .none = Wide P := congrArg (LTyR.prod (KeyR P)) allEnds
  have d (i) : D (.lab .part (out.prod (B.set .none)) (step i) (B.set .none)) := by
    rw [eq]
    exact roundType i P
  have pair : D (.eqLab (out.prod (B.set .none)) (.fst (step false)) (.fst (step true))
      (.arr Loc P (φ.both ψ))) := by
    rw [eq]
    exact ((common false P).transLab (common true P).symmLab).effEqLab rfl rfl
  exact (Cycles.project (P := .arr Loc A₀ φ) (Q := .arr Loc A₁ ψ) Der.stoup covered
    (show B = _ from rfl) (d false) (d true) pair (side false φ) (side true ψ)).equation

end SSA.FeedbackMeet.Overlap.Proofs
