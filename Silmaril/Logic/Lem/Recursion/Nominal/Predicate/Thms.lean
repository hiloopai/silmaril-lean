module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Predicate.Equations

/-! # Strict dependency and uniqueness for an arbitrary earlier predicate -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Core
variable {a : Subject} {I : TypeModel} (δ : TyEnv 0) {p : Option Prior} {c : a.tag}

/-- Only strict children in the selected member matter. See `Nominal.child_wf`. -/
theorem Clause.local_on (h : a.group.Realizes I) (u : Clause a p c) (xs : Inputs (I := I) δ a c)
    (g : Val δ (domain p) → Bool) (l r : Val δ a.self → Bool)
    (eq : ∀ y, Child h Fin.elim0 δ ⟨a.root, y⟩ ⟨a.root, h.make Fin.elim0 δ a.root c xs⟩ → l y = r y) :
    u.eval δ xs standard g l = u.eval δ xs standard g r :=
  Proofs.local_on δ h u xs g l r eq

namespace Program
variable (q : Program) (h : q.subject.group.Realizes I) (g : Val δ q.helper)

theorem equations : q.Equations δ h standard g (q.run δ h g) :=
  Proofs.equations δ q h g

theorem unique (l : Val δ q.type) (hl : q.Equations δ h standard g l) : l = q.run δ h g :=
  Proofs.unique δ q h g l hl

end Program
end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
