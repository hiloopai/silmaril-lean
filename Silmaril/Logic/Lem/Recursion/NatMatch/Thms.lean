module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.NatMatch.Solutions

/-! # Totality and uniqueness from one checked unfolding -/

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core

/-- Only the identification with algebraic power needs a monoid and
the parity law. Commutativity is unnecessary. -/
theorem square_eq_pow {α : Type} [Monoid α] (test : Nat → Bool)
    (even : ∀ n, 2 ≤ n → (test n = true ↔ n % 2 = 0)) (a b : α) (n : Nat) :
    square test (· * ·) a b n = a * b ^ n :=
  Proofs.square_eq_pow test even a b n

namespace Program
variable {I : TypeModel} {F : Fragment} {k : Kind} (p : Program F k)
  {M : Model F} {e : Arms F k} (ok : p.Validates M e)
include ok

theorem solves (δ : TyEnv 1) : e.Solves M δ (p.value M δ) := Proofs.solves ok δ

theorem solves_iff (δ : TyEnv 1) (f : Val δ k.type) : e.Solves M δ f ↔ f = p.value M δ :=
  ⟨fun h => Proofs.unique ok δ h (p.solves ok δ), fun eq => eq.symm ▸ p.solves ok δ⟩

theorem valid_iff (v : Model (Spine.decl k.type)) : e.Valid (M.sum v) ↔ v = p.table M := by
  refine ⟨fun h => ?_, fun eq => eq.symm ▸ p.solves ok⟩
  funext s c δ; cases c
  exact (p.solves_iff ok δ _).mp (h δ)

end Program
end Silmaril.Logic.Lem.Recursion.NatMatch
