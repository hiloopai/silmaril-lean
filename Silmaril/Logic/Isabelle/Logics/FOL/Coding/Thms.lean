module

public import Silmaril.Logic.Isabelle.Logics.FOL.Coding.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Coding.Basic

/-! # A common injection for IFOL, FOL and extensions of FOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

theorem termCode_injective {k} : Function.Injective (@termCode k) :=
  Proofs.Logic.Isabelle.Logics.FOL.Coding.termCode_injective

theorem Formula.code_injective {k} : Function.Injective (@Formula.code k) :=
  Proofs.Logic.Isabelle.Logics.FOL.Coding.formulaCode_injective

theorem Seq.code_injective : Function.Injective Seq.code :=
  Proofs.Logic.Isabelle.Logics.FOL.Coding.seqCode_injective

/-- Injective on the entire sequent, including scope. -/
def code : Seq ↪ ℕ := ⟨Seq.code, Seq.code_injective⟩

end Silmaril.Logic.Isabelle.Logics.FOL
