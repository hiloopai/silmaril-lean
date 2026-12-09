module

public import Silmaril.SSA.Sail.Structured.Effects.Defs
import Silmaril.Proofs.SSA.Sail.Structured.Effects.Correctness

/-! # Exact agreement for closed Sail 2017 effects -/

public section

namespace Silmaril.Sail.Structured.Effects2017

theorem Closed.mem_toList (es : Closed) (e : BaseEffect) :
    e ∈ es.toList ↔ es.Has e :=
  Proofs.Sail.Structured.Effects2017.mem_toList es e

theorem Closed.isPure_iff (es : Closed) : es.isPure = true ↔ es.Pure :=
  Proofs.Sail.Structured.Effects2017.isPure_iff es

theorem checkCompatible_iff (declared possible : Closed) :
    checkCompatible declared possible = true ↔ Compatible declared possible :=
  Proofs.Sail.Structured.Effects2017.checkCompatible_iff declared possible

theorem checkDeclaration_iff (declared possible : Closed) :
    checkDeclaration declared possible = true ↔ DeclarationOK declared possible :=
  Proofs.Sail.Structured.Effects2017.checkDeclaration_iff declared possible

/-- An explicit `pure` annotation requires the same absence of effects
as the §6.4 top-level let condition. -/
theorem checkDeclaration_pure_iff (possible : Closed) :
    checkDeclaration .pure possible = true ↔ possible.Pure := by
  simp [checkDeclaration_iff, DeclarationOK, Compatible, Closed.Has, Closed.Pure]

/-- A single membership discrepancy refutes an explicit declaration. -/
theorem checkDeclaration_false_of_mismatch {d p : Closed} {e : BaseEffect}
    (h : ¬(d.Has e ↔ p.Has e)) : checkDeclaration d p = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => h (((checkDeclaration_iff d p).mp ok).2 e)

end Silmaril.Sail.Structured.Effects2017
