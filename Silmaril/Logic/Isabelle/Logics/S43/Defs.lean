module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Presentation

@[expose] public section

/-! # Isabelle2026 `Sequents/S43.thy` over propositional LK0 -/

namespace Silmaril.Logic.Isabelle.Logics.S43

universe u

abbrev system := Modal0.system .literal

def axioms : Isabelle.Axioms := Modal0.axioms .literal

abbrev inst := Isabelle.family.{u}.obj axioms

/-- A companion calculus that requires an active modal formula at each π inference. -/
abbrev Guarded.system := Modal0.system (.regular .s43)

def Guarded.axioms : Isabelle.Axioms := Modal0.axioms (.regular .s43)

abbrev Guarded.inst := Isabelle.family.{u}.obj Guarded.axioms

end Silmaril.Logic.Isabelle.Logics.S43
