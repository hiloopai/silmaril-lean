module

public import Silmaril.SSA.Analysis.FileSize.Defs
public import Silmaril.SSA.Analysis.Memory.Thms
import Silmaril.Proofs.SSA.Analysis.FileSize.Copy

/-! # Permissions and readback for the file-size leaf in Neel Krishnaswami's typed SSA -/

public section

namespace Silmaril.SSA.Analysis.FileSize

open SimpleProfiles

theorem inputs_sound : inputs.Sound := Proofs.SSA.Analysis.FileSize.inputs_sound

theorem outputs_sound : outputs.Sound := Proofs.SSA.Analysis.FileSize.outputs_sound

theorem sources_checked : Checked flow (meaning flow sources) :=
  check_sound (es := edges) inputs_sound (by decide +kernel)

theorem targets_checked : Checked flow (meaning flow targets) :=
  check_sound (es := edges) outputs_sound (by decide +kernel)

theorem verdict_ok : verdict = .noAlias := by decide +kernel

variable {p q : Ptr} {h : Heap}

/-- The typed input fact specializes to a pointer at this point. -/
theorem separate (r : Reachable flow .copy ((p, q, ()), h)) :
    Memory.Separate grants (.store .i64 0) (.load .i64 24) q p := by
  have facts := reachable_sound (targets_checked.and sources_checked) r
  exact Memory.noAlias_sound verdict_ok facts.1 facts.2

/-- Every reached invocation succeeds, copies the old value and preserves
the source. There is no successful-return premise or bound on loop trips. -/
theorem copies (r : Reachable flow .copy ((p, q, ()), h)) :
    ∃ k, (fileSizeBody.tree (p, q, ())).runMem grants h = some (0#32, k) ∧
      load k .i64 q.toNat = load h .i64 (p.toNat + 24) ∧
      load k .i64 (p.toNat + 24) = load h .i64 (p.toNat + 24) :=
  Proofs.SSA.Analysis.FileSize.copies (separate r)

end Silmaril.SSA.Analysis.FileSize
