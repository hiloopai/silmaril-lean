module

public import Silmaril.Logic.Lem.Pattern.TupleArity.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.TupleArity

/-! # Exactness of the visible tuple arity check -/

public section
namespace Silmaril.Logic.Lem.Pattern.TupleArity

theorem consistent_iff (gs : Groups) : consistent gs = true ↔ Consistent gs :=
  Proofs.consistent_iff gs

/-- Keep the consistency proof without retaining the table in generated code. -/
@[expose] def check (s : Surface.Span) (gs : Groups) : Elaboration.Check (PLift (Consistent gs)) :=
  if h : consistent gs then .ok ⟨(consistent_iff gs).mp h⟩
  else Elaboration.reject s "pattern tuple arity mismatch"

theorem root_iff {s ps n} : ([], n) ∈ ofPattern ⟨s, .tuple ps⟩ ↔ n = ps.length := by
  simp [ofPattern, indexed, under]

theorem component_iff {s ps i pos n} :
    (Part.component i :: pos, n) ∈ ofPattern ⟨s, .tuple ps⟩ ↔
      ∃ p, ps[i]? = some p ∧ (pos, n) ∈ ofPattern p :=
  Proofs.component_iff

end Silmaril.Logic.Lem.Pattern.TupleArity
