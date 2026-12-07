module

public import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.RC11.CoherenceSupport

public section
namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n m : Nat} {e : Fin n ≃ Fin m} {x : Env n} {y : Env m}

theorem CoherenceSupport.of_check (ok : CoherenceSupport.check e x y = true) :
    CoherenceSupport e x y := checkedSupport ok

/-- The actual pinned coherence expression is invariant under reindexing
and changes outside its active dependency support. No visibility premise. -/
theorem CoherenceSupport.coherence_eq (h : CoherenceSupport e x y) (a b : Fin n) :
    coherence x a b = coherence y (e a) (e b) := coherenceReindex h a b

theorem CoherenceSupport.coherence_iff (h : CoherenceSupport e x y) :
    (∀ a, ¬ (coherence x).Holds a a) ↔ ∀ b, ¬ (coherence y).Holds b b := coherenceIff h

end Silmaril.Cerberus.Bmc.Cat.RC11
