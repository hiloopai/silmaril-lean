module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Carriers.Source

/-! # Preservation under substitution and linking -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers
open Core Elaboration
variable {D : TypeModel} {n m : Nat}

/-- The surrounding type may use its parameters multiple times, under
arrows, products, lists or any other nominal type constructor. -/
theorem EqualAt.inContext (a : Ty m) (σ τ : Fin m → Ty n) (h : ∀ i, EqualAt D (σ i) (τ i)) :
    EqualAt D (a.subst σ) (a.subst τ) :=
  Proofs.inContext a σ τ h

/-- Recover the original typed operands and equality at every assignment
in the final model. The only inputs are a development, a source
occurrence and selection at the development's target. -/
theorem linked {t inputs owner dst p xs rhs} {q : Prepared}
    (b : DevelopmentWith (q.rules t) q.groups.types inputs)
    (src : InSources inputs owner (.directive (.typeRep dst p xs rhs)))
    (on : active t (.directive (.typeRep dst p xs rhs))) :
    ∃ (s : Scope) (k : Key) (ps : List String) (a r : Ty ps.length),
      s.path = owner ∧ Address s.visible .ty p k ∧ typeFormals xs = some ps ∧ ps.Nodup ∧
      TypeIn s.visible ps (appliedSource p ps) a ∧ TypeIn s.visible ps rhs.val r ∧
      EqualAt b.world.types a r :=
  Proofs.linked b src on

end Silmaril.Logic.Lem.Directives.Linker.Carriers
