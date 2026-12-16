module

public import Silmaril.SSA.LexEquations.Region.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Back.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms

/-! # Readback for the converse of (E3)

Neel Krishnaswami, *ssa-v2*, `notes/ssa.md` §§2.7–2.8 and §5 point 3,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
-/

@[expose] public section

namespace SSA.LexEquations

variable {S : Sig} {Γ L : Ctx S}

/-- Read back a label-calculus region over a list of exits, restoring their positions. -/
def readback (q : Reg S Γ (lty L)) : Rgn S Γ L :=
  q.backRgn.lren (Ren.ofLty L)

end SSA.LexEquations
