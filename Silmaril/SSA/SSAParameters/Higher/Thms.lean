module

public import Silmaril.SSA.SSAParameters.Higher.Defs
import Silmaril.Proofs.SSA.SSAParameters.Higher

/-! Literal function references, lexical scope and the nesting-dominance theorem. -/

public section

namespace SSA.Parameters.Higher.Program

open SSA.Ord

variable {B C : Type} (P : Program B C) {D : B → Option B}
  {r p n x : Option B} {path : List (Option B)}

/-- §3.1, equations 7–11 of Leißa and Griebler. Leastness follows from `Flow.live_least`. -/
theorem live_iff :
    x ∈ P.flow.live n ↔
      (.inl x ∈ P.names n ∨ ∃ b, .inr b ∈ P.names n ∧ x ∈ P.flow.live (some b)) ∧ x ≠ n :=
  Proofs.live_iff P

theorem body_live {e : Expr B C 0} (he : P.body n = some e) :
    x ∈ P.flow.live n ↔ x ∈ P.support e ∧ x ≠ n := by
  rw [live_iff, names, he]
  rfl

theorem layout_iff : P.Layout D ↔ P.flow.IsDer D :=
  Proofs.layout_iff P

/-- Krishnaswami's inductive dom rule, with LF in place of direct jump destinations. -/
theorem layout_iff_derives [Finite B] : P.Layout D ↔ P.flow.Derives D :=
  (P.layout_iff).trans Flow.derives_iff.symm

theorem layout_closed (h : P.Layout D) : P.flow.live none = ∅ :=
  Proofs.layout_closed P h

theorem closed_layout (hr : ∀ b, P.flow.Reach (some b)) (h : P.flow.live none = ∅) :
    P.Layout P.flow.nestingTree :=
  Proofs.closed_layout P hr h

theorem exists_layout_iff (hr : ∀ b, P.flow.Reach (some b)) :
    (∃ D, P.Layout D) ↔ P.flow.live none = ∅ :=
  ⟨fun ⟨_, h⟩ => P.layout_closed h, fun h => ⟨_, P.closed_layout hr h⟩⟩

theorem wellFormed_of_layout (h : P.Layout D) : P.WellFormed :=
  Proofs.wellFormed_of_layout P h

/-- The only cycle to exclude is a strict dependency of the root on p. -/
theorem nesting_path (noBack : P.encloses p r → r = p) (hp : P.encloses p n)
    (hl : P.flow.Path r n path) : p ∈ path :=
  Proofs.nesting_path P noBack hp hl

/-- Leißa and Griebler, Theorem 1. Holds even before restricting paths to
nodes nested by the chosen root. The root may have free variables. -/
theorem nesting_dominance (wf : P.WellFormed) (hr : P.encloses r p) (hp : P.encloses p n)
    (hl : P.flow.Path r n path) : p ∈ path :=
  P.nesting_path (wf r p hr) hp hl

end SSA.Parameters.Higher.Program
