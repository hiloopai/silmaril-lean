module

public import Silmaril.Logic.Isabelle.Logics.FOL.Thms
public import Silmaril.Logic.Consequence.FirstOrder.Derivation.Thms

/-! # Ordinary first-order natural deduction in the Isabelle object language -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.FOL

open Silmaril.Consequence.FirstOrder

def Seq.ofUFOL (j : ND.Seq signature) : Seq :=
  ⟨j.k, j.ctx.map Formula.ofUFOL, Formula.ofUFOL j.goal⟩

/-- The existing checker-based system on the same signature. -/
abbrev nd := ND.system signature

end Silmaril.Logic.Isabelle.Logics.FOL
