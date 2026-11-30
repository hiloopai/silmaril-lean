module

import Silmaril.Science.GNSS.Corrections.Thms
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.GNSS.Corrections

open SLAS

noncomputable section

private def target : Satellite := .gps 2
private def other : Satellite := .qzss 0

private def obs : Observation Satellite () :=
  ⟨target, ⟨19⟩, 20000000⟩

private def ctx : Context () :=
  ⟨⟨20⟩, .l1ca, 183, 5, fun sv => if sv = target then some ⟨42, true, 30⟩ else none,
    fun sv => sv == target⟩

private def frame (time : ℝ) (id : Nat) : MessageRef () := ⟨183, ⟨time⟩, id⟩

private def correction : DGPS () :=
  ⟨frame 15 4, 1, 2, 5, true, [target], fun sv => if sv = target then some (-80) else none⟩

private def decoded : Decoded () :=
  ⟨⟨frame 10 1, 1, [target, other]⟩,
    ⟨frame 11 2, 1, 2, [target], fun sv => if sv = target then some 42 else none⟩,
    ⟨frame 12 3, fun sv => if sv = target then some true else none⟩, [correction]⟩

private def run (data : Decoded ()) := stage ctx (some data) obs

private def replace (c : DGPS ()) : Decoded () := { decoded with corrections := [c] }

private def expected : Adjustment (Source ()) :=
  ⟨-3.20, ⟨frame 10 1, frame 11 2, frame 15 4, frame 12 3, 5, target, 1, 2, 42⟩⟩

local macro "check_slas" : tactic =>
  `(tactic| norm_num [run, stage, select, replace, decoded, correction, ctx, obs, withinAge,
    frame, target, other, expected, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw])

private theorem accepted : run decoded = .ok expected := by
  check_slas

-- Formula 5.5-1 and preservation of the observation key.
example : Stage.apply (stage ctx (some decoded)) obs =
    .ok ({ obs with pseudorangeMeters := 19999996.80 }, expected.source) := by
  change (run decoded).map _ = _
  rw [accepted]
  norm_num [Except.map, Adjustment.apply, obs, expected]

example : run (replace { correction with prc := fun _ => some (-2048) }) = .error .unavailablePRC := by
  check_slas

example : run (replace { correction with message := frame (-40) 4 }) = .error .outsideWindow := by
  check_slas

example : run (replace { correction with message := frame 21 4 }) = .error .outsideWindow := by
  check_slas

example : run { decoded with health := { decoded.health with message := frame (-10) 3 } } =
    .error .outsideWindow := by
  check_slas

example : run { decoded with corrections := [correction,
    { correction with message := frame 16 5, iodi := 3 }] } = .error .issueMismatch := by
  check_slas

example : run { decoded with corrections := [correction,
    { correction with message := frame 15 5 }] } = .error .ambiguousCorrection := by
  check_slas

example : run { decoded with corrections :=
    [{ correction with message := { frame 16 5 with l1sPrn := 184 } }, correction] } =
    .ok expected := by
  check_slas

example : run { decoded with mask := { decoded.mask with
    message := { frame 10 1 with l1sPrn := 184 } } } = .error .sourceMismatch := by
  check_slas

example : run { decoded with issues := { decoded.issues with iode := fun _ => some 43 } } =
    .error .issueMismatch := by
  check_slas

example : run (replace { correction with selected := [other] }) = .error .maskMismatch := by
  check_slas

example : stage ctx (some decoded) { obs with satellite := other } = .error .maskMismatch := by
  check_slas

example : stage { ctx with signal := .other } (some decoded) obs = .error .unsupportedSignal := by
  check_slas

example : stage { ctx with historyClear := fun _ => false } (some decoded) obs =
    .error .unhealthyOrSuppressed := by
  check_slas

example : run (replace { correction with stationHealthy := false }) =
    .error .unhealthyOrSuppressed := by
  check_slas

example : run { decoded with health := { decoded.health with healthy := fun _ => none } } =
    .error .unhealthyOrSuppressed := by
  check_slas

example : (stage ctx (some decoded)).andThen
    (fun _ => (.error .missingData : Except Rejection (Adjustment Unit))) obs =
    .error .missingData := by
  simp [Stage.andThen, ← show run decoded = stage ctx (some decoded) obs from rfl,
    accepted, bind, Except.bind]

example : CLAS.fresh .clock (⟨0⟩ : Instant ()) ⟨10⟩ = false ∧
    CLAS.fresh .orbit (⟨0⟩ : Instant ()) ⟨10⟩ = true := by
  norm_num [CLAS.fresh, withinAge]

example : EGNOS.admitsCorrection .gps true true = true := by decide

example : EGNOS.admitsCorrection .geo true true = false := by decide

example : EGNOS.admitsCorrection .gps true false = false := by decide

example : EGNOS.admitsAPVI (some ⟨39, 49⟩) = true ∧
    EGNOS.admitsAPVI (some ⟨40, 49⟩) = false := by
  norm_num [EGNOS.admitsAPVI]

end

end Silmaril.Science.GNSS.Corrections
