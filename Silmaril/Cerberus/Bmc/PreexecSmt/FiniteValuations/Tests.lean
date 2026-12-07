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

private def readMetadata {σ : Type} (q : Preexecution σ) : Metadata q :=
  ⟨fun _ => ⟨.ordinary 1, .load .relaxed⟩, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩⟩

private def m : Metadata p := readMetadata p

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

-- Zero bits supply one valuation, not the empty list.
example : (Logic.boolDomain 0).length = 1 := rfl

-- The read is active on equal bits. A satisfying assignment must be off-diagonal.
private def bitBody : CorePreexec.Body (Fin 2 → Bool) :=
  .branch (fun v => v 0 == v 1) (fun v => v 0 != v 1)
    (.action ⟨17, .pos, fun _ => true, "read"⟩) .pure
private def bitPreexec : Preexecution (Fin 2 → Bool) := (bitBody.sourceInput deps).build
private def bitMeta : Metadata bitPreexec := readMetadata bitPreexec
private def offDiagonal (i : Fin 2) : Bool := i == 1

example : ¬ (script bitMeta [fun _ => false, fun _ => true]).Sat := by
  intro hs
  obtain ⟨v, hv, w, hw⟩ := (sat_iff bitMeta _).mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact noActive w (show WitnessSmt.Passes (m.fixed true) w from hw)
  · exact noActive w (show WitnessSmt.Passes (m.fixed true) w from hw)

example : (script bitMeta (Logic.boolDomain 2)).Sat :=
  (sat_boolDomain_iff bitMeta).mpr
    ⟨offDiagonal, ⟨id, fun _ => 1⟩, rfl, [true, true, true, true, true], rfl, rfl⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests
