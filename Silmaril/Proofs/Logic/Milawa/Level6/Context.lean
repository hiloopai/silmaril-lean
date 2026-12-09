module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs

public section

namespace Silmaril.Milawa.Level6.Proofs

private def sameMembers (left right : List Formula) : Bool :=
  left.all (fun f => decide (f ∈ right)) && right.all (fun f => decide (f ∈ left))

private theorem members {left right : List Formula} (checked : sameMembers left right = true)
    (f : Formula) : f ∈ left ↔ f ∈ right := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.1 f, checked.2 f⟩

private theorem axiomMembership (f : Formula) :
    f ∈ Source.axiomGates ↔ f ∈ Level5.Source.axioms :=
  members (left := Source.axiomGates) (right := Level5.Source.axioms) (by decide +kernel) f

private theorem theoremMembership (f : Formula) :
    f ∈ Source.theoremGates ↔ f = Source.notOfNotUnderIff ∨ f ∈ Level5.Source.theorems := by
  have shared := members
    (left := Source.level5TheoremGates ++ Source.level4TheoremGates ++ Source.level3TheoremGates)
    (right := Level5.Source.theorems) (by decide +kernel) f
  change f ∈ Source.notOfNotUnderIff :: _ ↔ _
  rw [List.mem_cons]
  exact or_congr Iff.rfl shared

theorem toLevel5 {ctx : Context} (ready : SourceContext ctx) : Level5.SourceContext ctx :=
  ⟨ready.arities.notArity, ready.arities.equalArity, ready.arities.iffArity, ready.arities.ifArity,
    fun f m => ready.hasAxiom f ((axiomMembership f).2 m),
    fun f m => ready.hasTheorem f ((theoremMembership f).2 (.inr m))⟩

theorem ofLevel5 {ctx : Context} (ready : Level5.SourceContext ctx)
    (added : Source.notOfNotUnderIff ∈ ctx.theorems) : SourceContext ctx where
  hasAxiom f m := ready.axioms f ((axiomMembership f).1 m)
  hasTheorem f m := by
    rcases (theoremMembership f).1 m with rfl | inherited
    · exact added
    · exact ready.theorems f inherited
  arities := ⟨ready.notArity, ready.equalArity, ready.iffArity, ready.ifArity⟩

theorem addedTheorem {ctx : Context} (ready : SourceContext ctx) :
    Source.notOfNotUnderIff ∈ ctx.theorems :=
  ready.hasTheorem _ ((theoremMembership _).2 (.inl rfl))

end Silmaril.Milawa.Level6.Proofs
