module

import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Cerberus.Bmc.CorePreexec.Defs

namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests

open Cat Preexec PreexecCat

-- A pre-lowered guarded read from the Core composer; no writer exists.
private def body : CorePreexec.Body Bool :=
  .branch id (! ·) (.action ⟨17, .pos, fun _ => true, "read"⟩) .pure

private def deps : DependencyCandidates := ⟨[], [], []⟩
private def p : Preexecution Bool := (body.sourceInput deps).build

example : CorePreexec.generate body deps = some p := rfl

private def m : Metadata p :=
  ⟨fun _ => ⟨.ordinary 1, .load .relaxed⟩, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩⟩

private def choices : WitnessSmt.Choices (ids p).length := ⟨id, fun _ => 1⟩

private theorem inactivePasses : WitnessSmt.Passes (m.fixed false) choices :=
  ⟨rfl, [true, true, true, true, true], rfl, rfl⟩

private theorem noActive (w : WitnessSmt.Choices (ids p).length) : ¬ WitnessSmt.Passes (m.fixed true) w := by
  intro hw
  let i : Vertex p := ⟨0, by decide⟩
  have h := hw.1
  rw [BaseWitness.Witness.check, Bool.and_eq_true, Bool.and_eq_true] at h
  have hread := List.all_eq_true.mp h.1.1 i (mem_vertices i)
  have hsrc := (BaseWitness.checkRead_iff ((m.fixed true).witness w) (m.fixed true).active i).mp
    hread ⟨rfl, rfl⟩
  exact Bool.noConfusion hsrc.1

example : ¬ (script m [true]).Sat := by
  intro hs
  obtain ⟨v, hv, w, hw⟩ := (sat_iff m [true]).mp hs
  have he : v = true := by simpa using hv
  subst v
  exact noActive w hw

-- A model for the inactive branch also satisfies the union with the failing
-- active branch present. The selector still takes the bounded value 0.
example : (script m [true, false]).Holds (WitnessSmt.encode choices) := by
  apply (holds_iff m [true, false] _).mpr
  refine ⟨false, by simp, ?_⟩
  exact (WitnessSmt.script_holds_iff (m.fixed false) (WitnessSmt.encode_wellTyped choices)
    (WitnessSmt.encode_represents choices)).mpr inactivePasses

example : ¬ (script m []).Sat := empty_unsat m

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests
