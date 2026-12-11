module

public import Silmaril.Calculi.ForspCheck.Checker
public import Silmaril.Calculi.ForspSyntax.Thms
public import Silmaril.Calculi.ForspTyped.Thms
import Silmaril.Proofs.Calculi.ForspCheck.File

/-! # Soundness of reference Forsp text checking -/

public section
namespace Silmaril.Calculi.ForspCheck

open ForspTyped
open ForspSyntax (Macros runFile)

variable {text : String} {macros : Macros} {hints : Hints} {t : Shape}

/-- Raw certificates also support open programs. Execution results for
these programs require an input related at the declared context and shape. -/
theorem Checked.wellTyped {Γ : Ctx} {s : Shape} {body : Forsp.Reference.Value}
    (c : Checked Γ s body) : WellTyped Γ s body c.bindings c.shape :=
  ⟨c.code, c.erases⟩

/-- Successful file checking entails termination, agreement with the
denotation and absence of faults at every budget of the actual file runner. -/
theorem CheckedFile.safe (c : CheckedFile text macros) : c.Safe := Proofs.safe c

/-- Even the printable shape check suffices to obtain the certified
derivation and the end-to-end guarantees for the original file. -/
theorem fileShape_sound (h : fileShape text hints macros = .ok t) :
    ∃ c, checkFile text hints macros = .ok c ∧ c.program.shape = t ∧ c.Safe :=
  Proofs.accepted h

/-- Ground results are given exactly by the denotation, including when
intermediate values or final bindings are higher-order. -/
theorem CheckedFile.ground_iff (c : CheckedFile text macros) (hg : c.program.shape.Ground)
    (y : c.program.shape.Meaning) :
    c.denote.2 = y ↔ ∃ n out, runFile n text macros = .ok (.done out) ∧
      c.program.shape.Rel y out.stack := Proofs.ground c hg y

end Silmaril.Calculi.ForspCheck
