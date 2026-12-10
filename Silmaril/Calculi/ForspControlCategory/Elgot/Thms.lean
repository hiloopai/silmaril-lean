module

public import Silmaril.Calculi.ForspControlCategory.Ports.Thms
public import Silmaril.Calculi.ForspElgot.Relational.Thms
import Silmaril.Proofs.Calculi.ForspControlCategory.Expression

/-! # Observing a port arrow as a monadic Forsp value -/

public section
namespace Silmaril.Calculi.ForspControlCategory

open ForspControl ForspElgot
open scoped Elgot.Nondet

universe u

variable {α Φ W : Type} {rel : Spec α Φ W} {m n : Nat} {xs : Code α Φ}
  {p : Program α Φ} {f : Arrow α W m n} {v : Object α Φ} {out : Store α Φ W}

/-- Expression evaluation pops the boxed transfer and leaves precisely
the caller's suffix, original environment and updated world. -/
theorem Realizes.expression (hp : Realizes rel p f) (i : Port α W m) :
    (.ok v, out) ∈ₘ (denoteValue rules (relational rel) p.body).run.run (frame xs i) ↔
      ∃ j, (i, j) ∈ f.rel ∧ v = box (transfer j.1.val j.2.1) ∧ out = ⟨library, xs, j.2.2⟩ :=
  Proofs.expression hp i

/-- Apply to `compile_realizes` or to a composition using `Realizes.seq`.
Observation must preserve iteration and agree on primitive replies. -/
theorem Realizes.observed_expression {M : Type → Type u} [Monad M] [Elgot.Iterate M]
    (hp : Realizes rel p f) (i : Port α W m)
    (I : Interpretation (Forsp.Carriers.lists Name (Data α Φ) Prim W) M)
    (φ : IterHom M SetM) (same : I.rules = rules) (agree : φ.handler I.handler = relational rel) :
    (.ok v, out) ∈ₘ φ.map ((I.expression p.body).run.run (frame xs i)) ↔
      ∃ j, (i, j) ∈ f.rel ∧ v = box (transfer j.1.val j.2.1) ∧ out = ⟨library, xs, j.2.2⟩ := by
  rw [Interpretation.expression, map_denoteValue, same, agree]
  exact hp.expression i

end Silmaril.Calculi.ForspControlCategory
