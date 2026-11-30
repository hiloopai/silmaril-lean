module

public import Silmaril.Logic.Smt.Convention.Defs
public import Silmaril.Logic.ATP.Thms

@[expose] public section

namespace Silmaril.Logic.Smt.Uflia.Convention

variable {U : Type} {A : Signature U} {background : Set (Formula A)}

/-- Built-in Boolean negation in every theory model complements satisfaction. -/
theorem holds_neg (M : Model A) (φ : Formula A) : M.Holds (neg φ) ↔ ¬ M.Holds φ := by
  change (!M.eval φ) = true ↔ ¬ M.eval φ = true
  cases M.eval φ <;> simp

theorem negationComplete (p : Problem A background) : p.NegationComplete neg := by
  rcases p with ⟨_, _ | φ⟩
  · trivial
  · exact fun M => (holds_neg M φ).2

theorem negationSound (p : Problem A background) : p.NegationSound neg := by
  rcases p with ⟨_, _ | φ⟩
  · trivial
  · exact fun M => (holds_neg M φ).1

/-- The SMT instance uses ATP refutation with the theory's actual negation. -/
theorem valid_iff_refutation (p : Problem A background) :
    p.Valid ↔ (room A).Unsatisfiable (p.refutation neg) :=
  p.valid_iff_refutation (negationSound p) (negationComplete p)

end Silmaril.Logic.Smt.Uflia.Convention
