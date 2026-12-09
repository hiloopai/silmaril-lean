module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort}

/-- The instruction output sees the result. The caller's contexts
and residual resources are weakened into the same value scope. -/
def LayoutInstructionJudgment.tailJudgment (instr : LayoutInstructionJudgment Γ)
    (C : LayoutContinuations Γ) (frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ)) :
    LayoutBodyJudgment (.val :: Γ) :=
  let lift : Substitution Γ (.val :: Γ) := Substitution.weakenVal
  ⟨instr.external.replace lift, instr.localLifetimes.replace lift, C.map (·.subst lift),
    instr.output ++ frame.subst lift, code⟩

def LetTail.layoutJudgment (tail : LetTail Γ) (instr : LayoutInstructionJudgment Γ)
    (C : LayoutContinuations Γ) (frame : LayoutResources Γ) : LayoutBodyJudgment (.val :: Γ) :=
  instr.tailJudgment C frame (.plain tail.code)

def LayoutInstructionJudgment.letBody (instr : LayoutInstructionJudgment Γ) (tail : LetTail Γ)
    (C : LayoutContinuations Γ) (input : LayoutResources Γ) : LayoutBodyJudgment Γ :=
  ⟨instr.external, instr.localLifetimes, C, input, .letIn instr.code tail⟩

def LayoutInstructionJudgment.letLayoutBody (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input : LayoutResources Γ) : LayoutBodyJudgment Γ :=
  ⟨instr.external, instr.localLifetimes, C, input, .letLayout instr.code tail⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
