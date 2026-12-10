module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Presentation

@[expose] public section

/-! # Isabelle2026 `Sequents/S4.thy` over propositional LK0 -/

namespace Silmaril.Logic.Isabelle.Logics.S4

universe u

abbrev system := Modal0.system (.regular .s4)

def axioms : Isabelle.Axioms := Modal0.axioms (.regular .s4)

abbrev inst := Isabelle.family.{u}.obj axioms

end Silmaril.Logic.Isabelle.Logics.S4
