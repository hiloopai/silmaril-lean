module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Collect.Fold

/-! # Descent, locality and unique ordered collection -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Core
open Variant (root)
variable {v : Variant} {b : Ty 0} {I : TypeModel} (δ : TyEnv 0) {c : v.tag}
  (h : v.group.Realizes I) (u : Clause v b c) (xs : Inputs (I := I) δ v c)

/-- The order is well founded by `Nominal.child_wf`. -/
theorem Clause.descent {y} (hy : y ∈ u.children δ xs) :
    Child h Fin.elim0 δ ⟨root, y⟩ ⟨root, h.make Fin.elim0 δ root c xs⟩ :=
  Proofs.descent δ h u xs hy

theorem Clause.local_on (f g : Val δ v.self → List (Val δ b))
    (same : ∀ y ∈ u.children δ xs, f y = g y) : u.eval δ xs standard f = u.eval δ xs standard g :=
  Proofs.local_on δ u xs f g same

namespace Program
variable (p : Program) (h : p.variant.group.Realizes I)

theorem equations : p.Equations δ h standard (p.run δ h) :=
  Proofs.equations δ p h

theorem unique (f : Val δ p.type) (eqn : p.Equations δ h standard f) : f = p.run δ h :=
  Proofs.unique δ p h f eqn

end Program
end Silmaril.Logic.Lem.Recursion.Nominal.Collect
