module

public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Two Lem files with inferred definitions and two assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Examples

/-- The dependent file comes first in the input. -/
def sources : Sources :=
  [("b.lem", "import A\nassert p : A.x\nassert q : let y = A.x in y"),
   ("a.lem", "let id y = y\nlet x = id true")]

/-- Both labels denote assertions. The HOL certificate transfers the first
to the second in every interpretation. Both compute to true in the linked
definition model for every interpretation of type families. -/
def Assertions (d : SourceDevelopment .hol sources) : Prop :=
  let b := d.development
  ∃ p q, b.claim? ["B", "p"] = some p ∧ b.claim? ["B", "q"] = some q ∧
    p.kind = .assertion ∧ q.kind = .assertion ∧ Nonempty (Certificate [p] q) ∧
    Silmaril.Inst.Institution.Entails Core.institution (S := b.world.frag)
      {r | r ∈ [p.term.close]} q.term.close ∧
    ∀ D : Core.TypeModel, @Claim.value _ D p = true ∧ @Claim.value _ D q = true

end Silmaril.Logic.Lem.Elaboration.Examples
