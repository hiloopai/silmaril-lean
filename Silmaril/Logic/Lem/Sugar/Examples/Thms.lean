module

public import Silmaril.Logic.Lem.Sugar.Examples.Defs
import Silmaril.Proofs.Logic.Lem.Sugar.Examples

/-! # Verified Lem expression and file examples -/

public section
namespace Silmaril.Logic.Lem.Sugar.Examples
attribute [local instance] Core.TypeModel.unit

/-- Parsing and checking succeed, and every natural belongs to the resulting set. -/
theorem unbounded :
    ∃ t, logicalTerm "{x | forall x | true}" (setTy .nat) = .ok t ∧
      ∀ y : Nat, t.value logicalModel Fin.elim0 y = true :=
  Proofs.unbounded

/-- The actual two-file parser and linker succeed, and the assertion runs
to true in the designated model. No hypothesis about the checker is needed. -/
theorem linked :
    ∃ d, Elaboration.linkSourcesWith _ _ fileHooks files = .ok d ∧
      d.development.claims.map Elaboration.Claim.run = [true] :=
  Proofs.linked

/-- Source inference determines the unrestricted variable's type from the
higher-order parameter. The linked function tests the entire infinite domain. -/
theorem every :
    ∃ f, linkedEvery = .ok f ∧ ∀ p, f p = true ↔ ∀ n : Nat, p n = true :=
  Proofs.every

/-- The executable file component handles an infinite element type when
the set is enumerated. Repeating the first element adds no condition. -/
theorem bounded :
    ∃ f, linkedBounded = .ok f ∧ ∀ a b p, f a b p = true ↔ p a = true ∧ p b = true :=
  Proofs.bounded

/-- The pair binds a new b only after checking the domain. The element
supplies the type of every empty list. Repeated inputs stay in place. -/
theorem pairs :
    ∃ seq, linkedPairs = .ok seq ∧ ∀ f b, seq f b = [f [] b, f [] false, f [] b] :=
  Proofs.pairs

end Silmaril.Logic.Lem.Sugar.Examples
