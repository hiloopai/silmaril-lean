module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Presentation

@[expose] public section

/-! # Isabelle2026 `Sequents/T.thy` over propositional LK0 -/

namespace Silmaril.Logic.Isabelle.Logics.T

universe u

abbrev system := Modal0.system (.regular .t)

def axioms : Isabelle.Axioms := Modal0.axioms (.regular .t)

abbrev inst := Isabelle.family.{u}.obj axioms

end Silmaril.Logic.Isabelle.Logics.T
